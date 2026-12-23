module

public import Mettapedia.Validation.Lean.PeTTa.Rebuild
public import Mettapedia.Validation.Lean.PeTTa.Marks

/-!
# Computing loose-variable and universe information

A binder consumes a single loose index in its body. In the actual
program the subtraction can be negative, and the maximum with the
other child makes it nonnegative again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Serial (Outputs)
namespace Syntax

def larger := form "if" [form "<" [.var "a",.var "b"],.var "b",.var "a"]
def marked (j m o y : Atom) := form "Marks" [j,m,o,y]
def markedVars (j m o y : String) := marked (.var j) (.var m) (.var o) (.var y)
def unbind := form "-" [.var "k",.var "under"]
def either (a b : String) := form "kernel:either" [.var a,.var b]
def letBit := form "if" [form "==" [.var "kind",.symbol "Let"],Effects.boolean true,either "y" "z"]
def combined := marked (form "kernel:larger" [.var "j",unbind])
  (form "kernel:larger" [.var "m",.var "n"]) (either "o" "p") letBit
def mark (x : String) := form "kernel:marks" [.var x]
def mergeMarks := form "let*" [.expression [
    .expression [markedVars "j" "m" "o" "y",mark "a"],
    .expression [markedVars "k" "n" "p" "z",mark "b"]],combined]
def markedIndex (x : String) := form "+" [.var x,number 1]
def has (x : String) := TestSyntax.action Universe.Syntax.has (.var x)
def markedLocal := form "let" [markedVars "_k" "_n" "p" "z",mark "a",
  marked (number 0) (markedIndex "n") (.var "p") (.var "z")]
def hasAny := form "kernel:some" [form "Is" [Effects.boolean true],
  form "kernel:each" [Universe.Syntax.has,.var "ls"]]
def leafMarks := casesOn (.var "form") [
  (form "Bound" [.var "i"],marked (markedIndex "i") (number 0) (Effects.boolean false) (Effects.boolean false)),
  (form "Local" [.var "n",.var "a"],markedLocal),
  (form "Sort" [.var "l"],marked (number 0) (number 0) (has "l") (Effects.boolean false)),
  (form "Const" [.var "_c",.var "ls"],marked (number 0) (number 0) hasAny (Effects.boolean false)),
  (.var "______",Marks.closed.row)]
def summarize := casesOn (form "kernel:parts" [.var "form"]) [
  (form "Parts" [.var "kind",.var "under",.var "a",.var "b"],mergeMarks),(.symbol "Leaf",leafMarks)]

end Syntax

structure ComputesMarks (p : Program) : Prop where
  shape : Shapes p
  entry : Definition p "kernel:marks-of" [.var "form"] Syntax.summarize
  larger : Definition p "kernel:larger" [.var "a",.var "b"] Syntax.larger
  either : Definition p "kernel:either" [.var "a",.var "b"] Universe.Syntax.either
  read : FunctionAt p "kernel:marks" 1
  inert : Serial.callable p "Marks" = false

variable {p : Program} {s t : State} {b : Subst} {x y a b₁ : Atom}

theorem ComputesMarks.maximum (code : ComputesMarks p) (s : State) (i j : Nat) (k : Nat) :
    Applies p s "kernel:larger" [number i,Intern.int (j-k : Int)] s [number (max i (j-k))] := by
  let env : Subst := [("b",Intern.int (j-k : Int)),("a",number i)]
  apply code.larger.invoke (b := env) (by with_unfolding_all rfl)
  have cond : Returns p s env (form "<" [.var "a",.var "b"]) s
      [Effects.boolean ((i:Int) < j-k)] :=
    Returns.builtin₂ rfl rfl rfl rfl rfl (Returns.lookup _ _ (a := number i) rfl)
      (Returns.lookup _ _ (a := Intern.int (j-k : Int)) rfl) rfl
  apply Returns.branch cond
  simp only [decide_eq_true_eq]
  split
  · have eq : number (max i (j-k)) = Intern.int (j-k : Int) := by
      simp only [number,Intern.int]; congr 2; omega
    rw [eq]
    exact Returns.lookup _ _ rfl
  · rw [show max i (j-k) = i by omega]
    exact Returns.lookup _ _ rfl

theorem ComputesMarks.disjunction (code : ComputesMarks p) (s : State) (l r : Bool) :
    Applies p s "kernel:either" [Effects.boolean l,Effects.boolean r] s [Effects.boolean (l || r)] := by
  let env : Subst := [("b",Effects.boolean r),("a",Effects.boolean l)]
  apply code.either.invoke (b := env) (by with_unfolding_all rfl)
  apply Returns.branch (Returns.lookup _ _ (a := Effects.boolean l) rfl)
  cases l
  · exact Returns.lookup _ _ rfl
  · exact Returns.grounded _ _ _ _

private theorem ComputesMarks.values (code : ComputesMarks p) (s : State)
    (k : Branch) (l r : Marks) {env : Subst}
    (j : env.lookup "j" = some (number l.bound)) (m : env.lookup "m" = some (number l.locals))
    (o : env.lookup "o" = some (Effects.boolean l.levels)) (y : env.lookup "y" = some (Effects.boolean l.lets))
    (rb : env.lookup "k" = some (number r.bound)) (n : env.lookup "n" = some (number r.locals))
    (p' : env.lookup "p" = some (Effects.boolean r.levels)) (z : env.lookup "z" = some (Effects.boolean r.lets))
    (under : env.lookup "under" = some (number k.under))
    (kind : env.lookup "kind" = some (.symbol k.name)) :
    Returns p s env Syntax.combined s [(Marks.combine k l r).row] := by
  have sub : Returns p s env Syntax.unbind s [Intern.int (r.bound-k.under : Int)] := by
    apply Returns.builtin₂ rfl rfl rfl rfl rfl (Returns.lookup _ _ rb) (Returns.lookup _ _ under)
    rfl
  have high := code.maximum s l.locals r.locals 0
  rw [Nat.sub_zero,show Intern.int (r.locals - (0:Nat) : Int) = number r.locals by
    simp [Intern.int,number]] at high
  have letResult : Returns p s env Syntax.letBit s
      [Effects.boolean (k == .letE || l.lets || r.lets)] := by
    apply Returns.branch (Returns.equal (Returns.lookup _ _ kind) (Returns.symbol _ _ _ _))
    have other := code.either.dispatch.binary (b := env) rfl (Returns.lookup _ _ y)
      (Returns.lookup _ _ z) (code.disjunction s l.lets r.lets)
    cases k <;> first | exact other | exact Returns.grounded _ _ _ _
  exact Returns.fields (.cons (code.larger.dispatch.binary rfl
    (Returns.lookup _ _ j) sub (code.maximum s l.bound r.bound k.under))
    (.cons (code.larger.dispatch.binary rfl (Returns.lookup _ _ m) (Returns.lookup _ _ n) high)
      (.cons (code.either.dispatch.binary rfl (Returns.lookup _ _ o) (Returns.lookup _ _ p')
        (code.disjunction s l.levels r.levels)) (.cons letResult (.nil _))))) rfl code.inert

theorem ComputesMarks.branch (code : ComputesMarks p) (s : State) (k : Branch)
    {a b : Atom} {l r : Marks}
    (left : Applies p s "kernel:marks" [a] s [l.row])
    (right : Applies p s "kernel:marks" [b] s [r.row]) :
    Applies p s "kernel:marks-of" [k.node a b] s [(Marks.combine k l r).row] := by
  let base : Subst := [("form",k.node a b)]
  let args : Subst := [("b",b),("a",a),("under",number k.under),("kind",.symbol k.name)] ++ base
  let first : Subst := [("y",Effects.boolean l.lets),("o",Effects.boolean l.levels),
    ("m",number l.locals),("j",number l.bound)] ++ args
  let last : Subst := [("z",Effects.boolean r.lets),("p",Effects.boolean r.levels),
    ("n",number r.locals),("k",number r.bound)] ++ first
  apply code.entry.invoke (b := base) (by with_unfolding_all rfl)
  apply Returns.cases (bound := args) (code := Syntax.mergeMarks)
    (code.shape.parts.dispatch.unary rfl (Returns.lookup _ _ rfl) (code.shape.split s k a b))
      (by with_unfolding_all rfl)
  apply Returns.lets (compiled := form "let" [Syntax.markedVars "j" "m" "o" "y",Syntax.mark "a",
    form "let" [Syntax.markedVars "k" "n" "p" "z",Syntax.mark "b",Syntax.combined]]) rfl
  apply Returns.bind (bound := first) (code.read.unary rfl (Returns.lookup _ _ rfl) left)
    (by with_unfolding_all rfl)
  apply Returns.bind (bound := last) (code.read.unary rfl (Returns.lookup _ _ rfl) right)
    (by with_unfolding_all rfl)
  exact code.values _ k l r rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Terms

end Mettapedia.Validation.Lean.PeTTa
