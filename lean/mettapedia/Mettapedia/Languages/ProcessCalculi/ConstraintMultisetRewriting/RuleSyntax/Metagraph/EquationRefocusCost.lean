module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCursor

/-! # Exact redex inspection tariffs and limits of a saved focus
The unary contraction is `S x → x`, at the innermost authorized site.
Include initial discovery and the final failed search. Building the edits
and materializing paths are not free; neither is in this tariff. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCost
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions EquationRefocus

def zero : Tree := .leaf []
def nest : Nat → Tree | 0 => zero | n+1 => .node [] [nest n]
def ctx : Nat → Shell | 0 => .hole | n+1 => .underLink [] [] (ctx n) []
def rootRedex : Tree → Bool | .node [] [_] => true | _ => false
def path : Nat → Path | 0 => [] | n+1 => 0::path n

theorem fill (n : Nat) (t : Tree) : (ctx n).fill (.node [] [t]) = .node [] [(ctx n).fill t] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ctx,Shell.fill,ih]
theorem filled (n : Nat) : (ctx n).fill zero = nest n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ctx,Shell.fill,nest,ih]
theorem context_path (n : Nat) : (ctx n).path = path n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ctx,Shell.path,path,ih]

theorem cold (n : Nat) : seek anywhere rootRedex (nest (n+1)) = ⟨n+3,some (path n)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show nest (n+1+1) = .node [] [nest (n+1)] from rfl,seek,ports,ih]
    simp [anywhere,next,down,extra,path]; omega

theorem hot (n : Nat) : resume anywhere rootRedex (ctx (n+1)) zero = ⟨2,some (path n)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show ctx (n+1+1) = .underLink [] [] (ctx (n+1)) [] from rfl,resume,ih]
    simp [next,down,path]

/-- A real, selected contraction. The context remains valid for the
replacement and the final permitted root is the actual parent of the one
just contracted. -/
theorem contracts (n : Nat) :
    (seek anywhere rootRedex (nest (n+1))).found=some (ctx n).path ∧
      Edit (nest (n+1)) (ctx n).path zero (nest n) := by
  refine ⟨by rw [cold,context_path],?_⟩
  simpa only [fill,filled,nest] using (ctx n).put (.node [] [zero]) zero

def restartCost : Nat → Nat
  | 0 => (seek anywhere rootRedex zero).checks
  | n+1 => (seek anywhere rootRedex (nest (n+1))).checks + restartCost n
def afterCost : Nat → Nat
  | 0 => (resume anywhere rootRedex (ctx 0) zero).checks
  | n+1 => (resume anywhere rootRedex (ctx (n+1)) zero).checks + afterCost n
def retainedCost : Nat → Nat
  | 0 => (seek anywhere rootRedex zero).checks
  | n+1 => (seek anywhere rootRedex (nest (n+1))).checks + afterCost n

theorem restart_cost (n : Nat) : 2*restartCost n = n*n+5*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [restartCost,cold,Nat.mul_add,Nat.add_mul,Nat.succ_eq_add_one] using
      (show 2*(n+3+restartCost n)=(n+1)*(n+1)+5*(n+1)+2 by nlinarith only [ih])
theorem after_cost (n : Nat) : afterCost n = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [afterCost,hot,ih]; simp; omega
theorem retained_cost (n : Nat) : retainedCost n = 3*n+1 := by
  cases n with
  | zero => rfl
  | succ n => rw [retainedCost,cold,after_cost]; simp; omega

/-- In the actual nearest-parent cursor, the next application in this
family is reported with the untouched tail and empty local path after
exactly one pop. Reifying a root-relative path is not a transition cost. -/
theorem chain_cursor (parents : List EquationRefocusCursor.Layer) :
    let up : EquationRefocusCursor.Layer := ⟨[],[],[]⟩
    let r := EquationRefocusCursor.continueAt anywhere rootRedex (up::parents) zero (seek anywhere rootRedex zero)
    r.checks=2 ∧ r.pops=1 ∧ r.hit=some (parents,nest 1,[]) := by
  intro up r
  have local_ : seek anywhere rootRedex zero = ⟨1,none⟩ := rfl
  dsimp only [r]; rw [local_,EquationRefocusCursor.continueAt]
  let go := EquationRefocusCursor.continueAt anywhere rootRedex parents (nest 1) ⟨1,some []⟩
  change 1+go.checks=2 ∧ 1+go.pops=1 ∧ go.hit=some (parents,nest 1,[])
  dsimp only [go]; rw [EquationRefocusCursor.continueAt]; exact ⟨rfl,rfl,rfl⟩

def red : Tree := .leaf [true]
def isRed : Tree → Bool | .leaf [true] => true | _ => false
/-- The first child opens only after its sibling becomes a value. -/
def sibling : Policy := fun _ xs i =>
  if i=0 then match xs[1]? with | some (Tree.leaf []) => true | _ => false else true
def pair : Shell := .underLink [] [red] .hole []

theorem stale_focus :
    (seek sibling isRed (pair.fill red)).found=some [1] ∧
    (seek sibling isRed (pair.fill zero)).found=some [0] ∧
    (resume sibling isRed pair zero).found=none ∧ ¬PrefixStable sibling pair red zero := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro safe
  have wrong := safe.1 0 (by decide)
  contradiction

/-- Even a static placement map is insufficient if an edit installs a
rule matching an earlier sibling. The previous miss belonged to the old
equation inventory. A fresh lookup there cannot be skipped on this evidence. -/
theorem changed_rule_control :
    let c := Shell.underLink [] [.leaf [false]] .hole []
    let both : Tree → Bool := fun t => match t with | .leaf [_] => true | _ => false
    (seek anywhere isRed (c.fill red)).found=some [1] ∧
      (seek anywhere both (c.fill zero)).found=some [0] ∧ (resume anywhere both c zero).found=none := by
  exact ⟨rfl,rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCost
