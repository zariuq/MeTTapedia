module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawModels
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawContexts

/-!
# Following shared fields of an authored inference
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Patterns.Fields

open Judgments.Meaning (Assign Judgment readCall readArgs)

variable {g : Guards} {ds : List Declaration} {a : Assign Pattern}

def evaluate (a : Assign Pattern) (p : Pattern) := term 0 a (CoreReduction.bindNames [] p)

/-- A field is either a whole argument or an operand of its outer
constructor. Explicit applications are evaluated before comparison
and do not have observable input positions in their result. -/
structure Field where
  index : Nat
  operand : Option Nat := none
  deriving DecidableEq, Repr

def inside : Pattern → Option Nat → Option Pattern
  | p,none => some p
  | .apply op args,some k => if op = Pattern.evalHead then none else args[k]?
  | _,some _ => none

def get (args : List Pattern) (f : Field) :=
  args[f.index]?.bind fun p => inside p f.operand

theorem member {ps xs : List Pattern} {i : Nat} {p : Pattern}
    (read : terms 0 a (CoreReduction.bindNamesList [] ps) = some xs)
    (atInput : ps[i]? = some p) :
    ∃ x, xs[i]? = some x ∧ evaluate a p = some x := by
  induction ps generalizing xs i with
  | nil => simp at atInput
  | cons h t ih =>
    rw [CoreReduction.bindNamesList,terms] at read
    obtain ⟨x,seen,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,later,rfl⟩ := Option.map_eq_some_iff.mp more
    cases i with
    | zero => cases atInput; exact ⟨_,rfl,seen⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at atInput ⊢
      exact ih later atInput

theorem operand {p x v : Pattern} {n : Option Nat}
    (read : evaluate a p = some x) (occurs : inside p n = some v) :
    ∃ w, inside x n = some w ∧ evaluate a v = some w := by
  cases n with
  | none => cases occurs; exact ⟨_,rfl,read⟩
  | some i =>
    cases p <;> try contradiction
    rename_i op args
    rw [inside] at occurs
    split at occurs <;> try contradiction
    rename_i ordinary
    rw [evaluate,CoreReduction.bindNames,term] at read
    obtain ⟨xs,seen,output⟩ := Option.bind_eq_some_iff.mp read
    unfold build at output
    rw [ite_eq_right ordinary] at output
    split at output <;> cases output
    rw [inside,ite_eq_right ordinary]
    exact member seen occurs

theorem argument {As : List TypeExpr} {ps xs : List Pattern} {i : Nat} {p : Pattern}
    (read : readArgs (model g) [] a As ps = some xs)
    (occurs : ps[i]? = some p) :
    ∃ x, xs[i]? = some x ∧ evaluate a p = some x := by
  induction ps generalizing xs i As with
  | nil => simp at occurs
  | cons h t ih =>
    cases As <;> try contradiction
    erw [readArgs] at read
    obtain ⟨x,seen,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,later,rfl⟩ := Option.map_eq_some_iff.mp more
    cases i with
    | zero => cases occurs; exact ⟨_,rfl,seen⟩
    | succ i =>
      erw [List.getElem?_cons_succ] at occurs ⊢
      exact ih later occurs

variable {c d : Call} {u v : Judgment (model g) ds} {f k : Field}

theorem projected {p : Pattern} (read : readCall (model g) ds [] a c = some u)
    (occurs : get c.args f = some p) :
    ∃ x, get u.2 f = some x ∧ evaluate a p = some x := by
  erw [readCall] at read
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,args,rfl⟩ := Option.map_eq_some_iff.mp later
  obtain ⟨q,atInput,found⟩ := Option.bind_eq_some_iff.mp occurs
  obtain ⟨x,atOutput,reads⟩ := argument args atInput
  obtain ⟨y,child,readY⟩ := operand reads found
  exact ⟨y,Option.bind_eq_some_iff.mpr ⟨x,atOutput,child⟩,readY⟩

def same (c : Call) (f : Field) (d : Call) (k : Field) : Bool :=
  (get c.args f).isSome && get c.args f == get d.args k

/-- Two occurrences of one expression in a single rule have one
image, including when that expression is a binder application. -/
theorem equal (first : readCall (model g) ds [] a c = some u)
    (second : readCall (model g) ds [] a d = some v) (shared : same c f d k) :
    get u.2 f = get v.2 k := by
  obtain ⟨known,eq⟩ := Bool.and_eq_true_iff.mp shared
  obtain ⟨p,seen⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨x,hx,l⟩ := projected first seen
  obtain ⟨y,hy,r⟩ := projected second ((beq_iff_eq.mp eq).symm.trans seen)
  exact hx.trans (l.symm.trans (r.trans hy.symm))

def surround (name : String) (p : Pattern) : Pattern := .apply name [p]

def ordinary (name : String) : Bool :=
  name != Pattern.evalHead && name != Pattern.zipHead && name != Pattern.mapHead

theorem wrapped {name : String} {x y : Pattern} (ok : ordinary name)
    (read : evaluate a x = some y) :
    evaluate a (surround name x) = some (surround name y) := by
  simp only [ordinary,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨eval,zip⟩,map⟩ := ok
  unfold evaluate at read
  simp only [surround,evaluate,CoreReduction.bindNames,CoreReduction.bindNamesList,
    term,terms,read,Option.map_some,Option.bind_some,build,eval,zip,map,or_self,↓reduceIte]

/-- A common indexing rule wraps the level of one field in two
unary constructors. Both the shape and the sharing are checked. -/
def raises (outer inner : String) (c : Call) (f k : Field) : Bool :=
  ordinary outer && ordinary inner && (get c.args f).isSome &&
    (get c.args f).map (fun x => surround outer (surround inner x)) == get c.args k

theorem raised {outer inner : String}
    (read : readCall (model g) ds [] a c = some u) (yes : raises outer inner c f k) :
    get u.2 k = (get u.2 f).map (fun x => surround outer (surround inner x)) := by
  simp only [raises,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨okO,okI⟩,known⟩,eq⟩ := yes
  obtain ⟨p,seen⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨x,hx,l⟩ := projected read seen
  rw [seen,Option.map_some] at eq
  obtain ⟨y,hy,r⟩ := projected read eq.symm
  rw [hx,Option.map_some,hy]
  exact r.symm.trans (wrapped okO (wrapped okI l))

#print axioms projected
#print axioms equal
#print axioms raised

end Patterns.Fields

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
