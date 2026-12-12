module

public import Mettapedia.GSLT.Dedukti.LeanMinusLevelAdequacy

/-!
# The level codes of the theory with explicit substitution compute a normal form

For every level `l`, with any level variables, the code `|l|` reduces in the
level theory `pureTheoryExplicit`, hence in every theory that contains it, to
`normalCode (normalSet l)` (`code_reduces_normalSet`),
where `normalSet` is computed by Lean functions that follow the rules of `ΣU`,
corrected, one for one: sorted insertion and union of guard sets
(`insertSorted`, `unionSorted`), comparison of sets (`cmpList`), comparison and
dominance of sublevels (`cmpSub`, `leSub`), `addguard`, `incr`, and the
insertion with dominance test `addSub` (the corrected `Add`).

Each rule of `ΣU` is computed once on a term whose free variables stand for
its arguments (`reducesPure_inst`); control flow (`case`, `if`, `and`) is
reduced lazily via `reduces_case_eval`, `reduces_if_eval`, and
`reduces_and_eval`, list encodings share generic adequacy theorems
(`insert_reduces`, `fold_reduces`, `listCode_*`), and recursive calls are
reassembled by congruence and `Reduces.instantiate`.

## References

- F. Blanqui and R. Vaishnav, *Encoding Lean's Type Theory in Dedukti*,
  arXiv:2609.24604 (2026), Fig. 1 (`ΣU` and the Géran normal form `Max`).
- A. Assaf, G. Burel, R. Cauderlier, D. Delahaye, G. Dowek, C. Dubois,
  F. Gilbert, P. Halmagrand, O. Hermant, and R. Saillard, *Dedukti: a Logical
  Framework based on the λΠ-Calculus Modulo Theory* (2016).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.LeanMinus

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Sig lift subst subst0 lookupBody)
open Mettapedia.Logic.Relation (Confluent IsNormal)

/-- Rewrite an instance of a term with free variables into a term. -/
syntax "inst_simp" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| inst_simp $[$location]?) =>
    `(tactic| simp only [inst_app, inst_con, inst_var, assign, List.getD_cons_zero,
      List.getD_cons_succ, ap, apT, List.foldl] $[$location]?)

/-! ## Mirror functions -/

/-- A sublevel: `cst G c` or `var G x k`, with its guard `G`. -/
inductive Sublevel where
  | cst (guard : List Nat) (constant : Nat)
  | var (guard : List Nat) (index offset : Nat)
  deriving DecidableEq, Repr

/-- Sorted insertion, without duplicates, following the rules on `add`. -/
def insertSorted {α : Type} (compare : α → α → Ordering) (element : α) : List α → List α
  | [] => [element]
  | head :: rest =>
      match compare element head with
      | .lt => element :: head :: rest
      | .eq => head :: rest
      | .gt => head :: insertSorted compare element rest

/-- Sorted union, following the rules on `union`. -/
def unionSorted {α : Type} (compare : α → α → Ordering) : List α → List α → List α
  | [], other => other
  | head :: rest, other => insertSorted compare head (unionSorted compare rest other)

/-- Inclusion of sorted sets of naturals, following the rules on `incl`. -/
def inclNat : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | head :: rest, head' :: rest' =>
      match cmpNat head head' with
      | .lt => false
      | .eq => inclNat rest rest'
      | .gt => inclNat (head :: rest) rest'

/-- Comparison of sorted sets, following the rules on `cmpset`. -/
def cmpList {α : Type} (compare : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | head :: rest, head' :: rest' =>
      match compare head head' with
      | .lt => .lt
      | .eq => cmpList compare rest rest'
      | .gt => .gt

/-- Comparison of sublevels, following the rules on `cmpS`. -/
def cmpSub : Sublevel → Sublevel → Ordering
  | .cst _ _, .var _ _ _ => .lt
  | .var _ _ _, .cst _ _ => .gt
  | .cst guard constant, .cst guard' constant' =>
      match cmpList cmpNat guard guard' with
      | .lt => .lt
      | .eq => cmpNat constant constant'
      | .gt => .gt
  | .var guard index offset, .var guard' index' offset' =>
      match cmpList cmpNat guard guard' with
      | .lt => .lt
      | .eq =>
          match cmpNat index index' with
          | .lt => .lt
          | .eq => cmpNat offset offset'
          | .gt => .gt
      | .gt => .gt

/-- Dominance of sublevels, following the rules on `leS`. -/
def leSub : Sublevel → Sublevel → Bool
  | .var _ _ _, .cst _ _ => false
  | .cst guard constant, .cst guard' constant' => inclNat guard' guard && decide (constant ≤ constant')
  | .cst guard constant, .var guard' _ offset' =>
      inclNat guard' guard && decide (constant ≤ offset' + 1)
  | .var guard index offset, .var guard' index' offset' =>
      inclNat guard' guard && (decide (index = index') && decide (offset ≤ offset'))

/-- The guard of a sublevel. -/
def guardOfSub : Sublevel → List Nat
  | .cst guard _ => guard
  | .var guard _ _ => guard

/-- `addguard u v`: the guard of `v` added to that of `u`. -/
def addguardSub (first second : Sublevel) : Sublevel :=
  match first with
  | .cst guard constant => .cst (unionSorted cmpNat guard (guardOfSub second)) constant
  | .var guard index offset => .var (unionSorted cmpNat guard (guardOfSub second)) index offset

/-- `incr`. -/
def incrSub : Sublevel → Sublevel
  | .cst guard constant => .cst guard (constant + 1)
  | .var guard index offset => .var guard index (offset + 1)

/-- **`Add`, corrected**: insert a sublevel, dropping it if dominated and
dropping the elements it dominates. -/
def addSub (sublevel : Sublevel) : List Sublevel → List Sublevel
  | [] => [sublevel]
  | head :: rest =>
      if leSub sublevel head then head :: rest
      else if leSub head sublevel then addSub sublevel rest
      else insertSorted cmpSub head (addSub sublevel rest)

/-- The set of `succ`. -/
def succSet (set : List Sublevel) : List Sublevel := addSub (.cst [] 1) (set.map incrSub)

/-- The set of `max`. -/
def maxSet (first second : List Sublevel) : List Sublevel :=
  first.foldl (fun accumulated element => addSub element accumulated) second

/-- The set of `imax u v`, `v` given by the nonempty set `second`. -/
def guardedSet (first second accumulated : List Sublevel) : List Sublevel :=
  first.foldl (fun accumulated' element =>
    second.foldl (fun accumulated'' other => addSub (addguardSub element other) accumulated'')
      accumulated') accumulated

/-- The set of `imax`. -/
def imaxSet (first second : List Sublevel) : List Sublevel :=
  match second with
  | [] => []
  | _ :: _ => guardedSet first second second

/-- **The set of sublevels that the rules compute for a level.** -/
def normalSet : LeanLevel → List Sublevel
  | .zero => []
  | .succ level => succSet (normalSet level)
  | .max first second => maxSet (normalSet first) (normalSet second)
  | .imax first second => imaxSet (normalSet first) (normalSet second)
  | .param index => [.var [index] index 0]

/-! ## Codes -/

def natListCode : List Nat → Term
  | [] => ap "nil" [.con "N_code"]
  | head :: rest => ap "cons" [.con "N_code", numeral head, natListCode rest]

def sublevelCode : Sublevel → Term
  | .cst guard constant => ap "cst" [natListCode guard, numeral constant]
  | .var guard index offset => ap "var" [natListCode guard, numeral index, numeral offset]

def setCode : List Sublevel → Term
  | [] => ap "nil" [.con "S_code"]
  | head :: rest => ap "cons" [.con "S_code", sublevelCode head, setCode rest]

/-- The level whose set of sublevels is `set`. -/
def normalCode (set : List Sublevel) : Term := ap "Max" [setCode set]

/-- Generic closedness of a `nil`/`cons`-encoded list. -/
theorem listCode_closed {α : Type} {typeCode : Term} {elemCode : α → Term}
    {enc : List α → Term} (typeClosed : Closed typeCode)
    (elemClosed : ∀ a, Closed (elemCode a))
    (hNil : enc [] = ap "nil" [typeCode])
    (hCons : ∀ h t, enc (h :: t) = ap "cons" [typeCode, elemCode h, enc t]) :
    ∀ list : List α, Closed (enc list)
  | [] => hNil ▸ .app .con typeClosed
  | head :: rest =>
      hCons head rest ▸ .app (.app (.app .con typeClosed) (elemClosed head))
        (listCode_closed typeClosed elemClosed hNil hCons rest)

theorem natListCode_closed : ∀ list : List Nat, Closed (natListCode list) :=
  listCode_closed .con numeral_closed rfl (fun _ _ => rfl)

theorem sublevelCode_closed : ∀ sublevel : Sublevel, Closed (sublevelCode sublevel)
  | .cst guard constant => .app (.app .con (natListCode_closed guard)) (numeral_closed constant)
  | .var guard index offset =>
      .app (.app (.app .con (natListCode_closed guard)) (numeral_closed index)) (numeral_closed offset)

theorem setCode_closed : ∀ set : List Sublevel, Closed (setCode set) :=
  listCode_closed .con sublevelCode_closed rfl (fun _ _ => rfl)

/-! ## Putting reductions of the values back -/

theorem assign_pointwise {values values' : List Term}
    (pointwise : List.Forall₂ (Reduces pureTheoryExplicit) values values') :
    ∀ index, Reduces pureTheoryExplicit (assign values index) (assign values' index) := by
  induction pointwise with
  | nil => intro index; exact .refl
  | cons head _ ih =>
      intro index
      cases index with
      | zero => simpa [assign] using head
      | succ index => simpa [assign] using ih index

/-- Reduce the values of an instance, all at once. -/
theorem reduces_values {values values' : List Term}
    (pointwise : List.Forall₂ (Reduces pureTheoryExplicit) values values') (skeleton : Term) :
    Reduces pureTheoryExplicit (inst (assign values) skeleton) (inst (assign values') skeleton) :=
  Reduces.instantiate pureTheoryExplicit_orthogonal.closedBodies (assign_pointwise pointwise) skeleton 0

theorem closed_list {values : List Term} (closed : ∀ value ∈ values, Closed value) :
    ∀ value ∈ values, Closed value := closed

/-- Membership in a short list of values, for the closedness side conditions. -/
theorem closed_of_mem {values : List Term} (closed : List.Forall Closed values) :
    ∀ value ∈ values, Closed value :=
  List.forall_iff_forall_mem.mp closed

/-- Instantiate a kernel-checked schematic reduction with `List.Forall Closed` side condition. -/
private theorem reducesPure_step {skeleton result : Term} {fuel : Nat}
    (computed : evaluate pureSig pureRulesExplicit fuel skeleton = result)
    (values : List Term) (closed : List.Forall Closed values)
    (skeletonFlat : flatBelow values.length skeleton = true)
    (resultFlat : flatBelow values.length result = true) :
    Reduces pureTheoryExplicit (inst (assign values) skeleton) (inst (assign values) result) :=
  reducesPure_inst computed values (closed_of_mem closed) skeletonFlat resultFlat

/-- Kernel-checked schematic rule firing on standard closed encodings. -/
local macro "eval_step" fuel:term "," skel:term "," res:term "," vals:term : term =>
  `(reducesPure_step (skeleton := $skel) (result := $res) (fuel := $fuel) (by decide +kernel)
    $vals (by simp [numeral_closed, natListCode_closed, sublevelCode_closed, setCode_closed]) rfl rfl)

/-- Lazy reduction of a Dedukti `case` expression: reduce the scrutinee, dispatch via
`case_reduces`, and reduce only the selected branch to `target`. -/
private theorem reduces_case_eval (code : Term) {cTerm ltTerm eqTerm gtTerm target : Term}
    {outcome : Ordering}
    (hc : Reduces pureTheoryExplicit cTerm (cmpCode outcome))
    (hlt : outcome = .lt → Reduces pureTheoryExplicit ltTerm target)
    (heq : outcome = .eq → Reduces pureTheoryExplicit eqTerm target)
    (hgt : outcome = .gt → Reduces pureTheoryExplicit gtTerm target) :
    Reduces pureTheoryExplicit (ap "case" [code, cTerm, ltTerm, eqTerm, gtTerm]) target := by
  have hscrut : Reduces pureTheoryExplicit
      (ap "case" [code, cTerm, ltTerm, eqTerm, gtTerm])
      (ap "case" [code, cmpCode outcome, ltTerm, eqTerm, gtTerm]) :=
    Reduces.app (Reduces.app (Reduces.app (Reduces.app .refl hc) .refl) .refl) .refl
  refine hscrut.trans ((case_reduces code outcome ltTerm eqTerm gtTerm).trans ?_)
  cases outcome
  · exact hlt rfl
  · exact heq rfl
  · exact hgt rfl

/-- Lazy reduction of a Dedukti `if` expression: reduce the condition, dispatch via
`if_reduces`, and reduce only the selected branch to `target`. -/
private theorem reduces_if_eval (code : Term) {bTerm tTerm eTerm target : Term} {choice : Bool}
    (hb : Reduces pureTheoryExplicit bTerm (boolCode choice))
    (ht : choice = true → Reduces pureTheoryExplicit tTerm target)
    (he : choice = false → Reduces pureTheoryExplicit eTerm target) :
    Reduces pureTheoryExplicit (ap "if" [code, bTerm, tTerm, eTerm]) target := by
  have hcond : Reduces pureTheoryExplicit
      (ap "if" [code, bTerm, tTerm, eTerm])
      (ap "if" [code, boolCode choice, tTerm, eTerm]) :=
    Reduces.app (Reduces.app (Reduces.app .refl hb) .refl) .refl
  refine hcond.trans ((if_reduces code choice tTerm eTerm).trans ?_)
  cases choice
  · exact he rfl
  · exact ht rfl

/-- Reduce a Dedukti conjunction `and a b` by reducing both operands and firing `and_reduces`. -/
private theorem reduces_and_eval {aTerm bTerm : Term} {a b : Bool}
    (ha : Reduces pureTheoryExplicit aTerm (boolCode a))
    (hb : Reduces pureTheoryExplicit bTerm (boolCode b)) :
    Reduces pureTheoryExplicit (ap "and" [aTerm, bTerm]) (boolCode (a && b)) :=
  (Reduces.app (Reduces.app .refl ha) hb).trans (and_reduces a b)

/-! ## Naturals -/

/-- `eqN` compares two numerals. -/
theorem eqN_reduces (first second : Nat) :
    Reduces pureTheoryExplicit (ap "eqN" [numeral first, numeral second])
      (boolCode (decide (first = second))) := by
  have unfolded := eval_step 10, ap "eqN" [.var 0, .var 1],
    ap "case" [.con "B_code", ap "cmpN" [.var 0, .var 1], .con "false", .con "true", .con "false"],
    [numeral first, numeral second]
  inst_simp at unfolded
  refine unfolded.trans (reduces_case_eval (.con "B_code") (cmpN_reduces first second) ?_ ?_ ?_)
  · intro h; have := cmpNat_eq_lt.mp h; simp [boolCode, show first ≠ second by omega, Relation.ReflTransGen.refl]
  · intro h; simp [boolCode, cmpNat_eq_eq.mp h, Relation.ReflTransGen.refl]
  · intro h; have := cmpNat_eq_gt.mp h; simp [boolCode, show first ≠ second by omega, Relation.ReflTransGen.refl]

/-- `incl` decides inclusion of sorted sets of naturals. -/
theorem incl_reduces :
    ∀ first second : List Nat,
      Reduces pureTheoryExplicit
        (ap "incl" [.con "N_code", .con "cmpN", natListCode first, natListCode second])
        (boolCode (inclNat first second))
  | [], second => by
      have computed := eval_step 1,
        ap "incl" [.con "N_code", .con "cmpN", ap "nil" [.con "N_code"], .var 0],
        .con "true", [natListCode second]
      inst_simp at computed
      simpa [natListCode, inclNat, boolCode, ap, apT] using computed
  | head :: rest, [] => by
      have computed := eval_step 1,
        ap "incl" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1],
          ap "nil" [.con "N_code"]],
        .con "false", [numeral head, natListCode rest]
      inst_simp at computed
      simpa [natListCode, inclNat, boolCode, ap, apT] using computed
  | head :: rest, head' :: rest' => by
      have computed := eval_step 1,
        ap "incl" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1],
          ap "cons" [.con "N_code", .var 2, .var 3]],
        ap "case" [.con "B_code", ap "cmpN" [.var 0, .var 2], .con "false",
          ap "incl" [.con "N_code", .con "cmpN", .var 1, .var 3],
          ap "incl" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1], .var 3]],
        [numeral head, natListCode rest, numeral head', natListCode rest']
      inst_simp at computed
      refine (computed : Reduces pureTheoryExplicit _ _).trans
        (reduces_case_eval (.con "B_code") (cmpN_reduces head head') ?_ ?_ ?_)
      · intro h; simp [inclNat, h, boolCode, Relation.ReflTransGen.refl]
      · intro h; simp only [inclNat, h]; exact incl_reduces rest rest'
      · intro h; simp only [inclNat, h]; exact incl_reduces (head :: rest) rest'

/-! ## Sorted insertion, union and comparison of sets -/

/-- **`add` inserts into a sorted set**, for any type code and comparison
whose computation is known. -/
theorem insert_reduces {α : Type} (typeCode comparison : Term) (code : α → Term)
    (listCode : List α → Term) (compare : α → α → Ordering)
    (typeCodeClosed : Closed typeCode) (comparisonClosed : Closed comparison)
    (codeClosed : ∀ element, Closed (code element)) (listClosed : ∀ list, Closed (listCode list))
    (listNil : listCode [] = ap "nil" [typeCode])
    (listCons : ∀ head rest, listCode (head :: rest) = ap "cons" [typeCode, code head, listCode rest])
    (compared : ∀ first second,
      Reduces pureTheoryExplicit (apT comparison [code first, code second]) (cmpCode (compare first second))) :
    ∀ (element : α) (list : List α),
      Reduces pureTheoryExplicit (ap "add" [typeCode, comparison, code element, listCode list])
        (listCode (insertSorted compare element list))
  | element, [] => by
      have computed := reducesPure_step
        (skeleton := ap "add" [.var 0, .var 1, .var 2, ap "nil" [.var 0]])
        (result := ap "cons" [.var 0, .var 2, ap "nil" [.var 0]]) (fuel := 1) (by decide +kernel)
        [typeCode, comparison, code element]
        (by simp [typeCodeClosed, comparisonClosed, codeClosed]) rfl rfl
      inst_simp at computed
      rw [listNil, insertSorted, listCons, listNil]
      simpa [ap, apT] using computed
  | element, head :: rest => by
      have computed := reducesPure_step
        (skeleton := ap "add" [.var 0, .var 1, .var 2, ap "cons" [.var 0, .var 3, .var 4]])
        (result := ap "case" [ap "set" [.var 0], apT (.var 1) [.var 2, .var 3],
          ap "cons" [.var 0, .var 2, ap "cons" [.var 0, .var 3, .var 4]],
          ap "cons" [.var 0, .var 3, .var 4],
          ap "cons" [.var 0, .var 3, ap "add" [.var 0, .var 1, .var 2, .var 4]]])
        (fuel := 1) (by decide +kernel) [typeCode, comparison, code element, code head, listCode rest]
        (by simp [typeCodeClosed, comparisonClosed, codeClosed, listClosed]) rfl rfl
      inst_simp at computed
      have ih := insert_reduces typeCode comparison code listCode compare
        typeCodeClosed comparisonClosed codeClosed listClosed listNil listCons compared element rest
      rw [listCons]
      refine (computed : Reduces pureTheoryExplicit _ _).trans
        (reduces_case_eval (ap "set" [typeCode]) (compared element head) ?_ ?_ ?_)
      · intro h; simp only [insertSorted, h]; rw [listCons, listCons]; exact .refl
      · intro h; simp only [insertSorted, h]; rw [listCons]; exact .refl
      · intro h; simp only [insertSorted, h]; rw [listCons]; exact Reduces.app .refl ih

/-- `add` on sorted sets of naturals. -/
theorem insertNat_reduces (element : Nat) (list : List Nat) :
    Reduces pureTheoryExplicit (ap "add" [.con "N_code", .con "cmpN", numeral element, natListCode list])
      (natListCode (insertSorted cmpNat element list)) :=
  insert_reduces (.con "N_code") (.con "cmpN") numeral natListCode cmpNat .con .con numeral_closed
    natListCode_closed rfl (fun _ _ => rfl) (fun first second => by
      simpa [ap, apT] using cmpN_reduces first second) element list

/-- **`union` of sorted sets of naturals.** -/
theorem union_reduces :
    ∀ first second : List Nat,
      Reduces pureTheoryExplicit
        (ap "union" [.con "N_code", .con "cmpN", natListCode first, natListCode second])
        (natListCode (unionSorted cmpNat first second))
  | [], second => by
      have computed := eval_step 1,
        ap "union" [.con "N_code", .con "cmpN", ap "nil" [.con "N_code"], .var 0],
        .var 0, [natListCode second]
      inst_simp at computed
      simpa [natListCode, unionSorted, ap, apT] using computed
  | head :: rest, second => by
      have computed := eval_step 1,
        ap "union" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1], .var 2],
        ap "add" [.con "N_code", .con "cmpN", .var 0,
          ap "union" [.con "N_code", .con "cmpN", .var 1, .var 2]],
        [numeral head, natListCode rest, natListCode second]
      inst_simp at computed
      simp only [natListCode, unionSorted]
      exact (computed : Reduces pureTheoryExplicit _ _).trans
        ((Reduces.app .refl (union_reduces rest second)).trans (insertNat_reduces head _))

/-- **`cmpset` compares sorted sets of naturals.** -/
theorem cmpset_reduces :
    ∀ first second : List Nat,
      Reduces pureTheoryExplicit
        (ap "cmpset" [.con "N_code", .con "cmpN", natListCode first, natListCode second])
        (cmpCode (cmpList cmpNat first second))
  | [], [] => reducesPure_of_evaluate (fuel := 1) (by decide +kernel)
  | [], head :: rest => by
      have computed := eval_step 1,
        ap "cmpset" [.con "N_code", .con "cmpN", ap "nil" [.con "N_code"],
          ap "cons" [.con "N_code", .var 0, .var 1]],
        .con "lt", [numeral head, natListCode rest]
      inst_simp at computed
      simpa [natListCode, cmpList, cmpCode, ap, apT] using computed
  | head :: rest, [] => by
      have computed := eval_step 1,
        ap "cmpset" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1],
          ap "nil" [.con "N_code"]],
        .con "gt", [numeral head, natListCode rest]
      inst_simp at computed
      simpa [natListCode, cmpList, cmpCode, ap, apT] using computed
  | head :: rest, head' :: rest' => by
      have computed := eval_step 1,
        ap "cmpset" [.con "N_code", .con "cmpN", ap "cons" [.con "N_code", .var 0, .var 1],
          ap "cons" [.con "N_code", .var 2, .var 3]],
        ap "case" [.con "C_code", ap "cmpN" [.var 0, .var 2], .con "lt",
          ap "cmpset" [.con "N_code", .con "cmpN", .var 1, .var 3], .con "gt"],
        [numeral head, natListCode rest, numeral head', natListCode rest']
      inst_simp at computed
      refine (computed : Reduces pureTheoryExplicit _ _).trans
        (reduces_case_eval (.con "C_code") (cmpN_reduces head head') ?_ ?_ ?_)
      · intro h; simp [cmpList, h, cmpCode, Relation.ReflTransGen.refl]
      · intro h; simp only [cmpList, h]; exact cmpset_reduces rest rest'
      · intro h; simp [cmpList, h, cmpCode, Relation.ReflTransGen.refl]

/-- `cmpG` is `cmpset N_code cmpN`. -/
theorem cmpG_reduces (first second : List Nat) :
    Reduces pureTheoryExplicit (ap "cmpG" [natListCode first, natListCode second])
      (cmpCode (cmpList cmpNat first second)) := by
  have unfolded := eval_step 1, ap "cmpG" [.var 0, .var 1],
    ap "cmpset" [.con "N_code", .con "cmpN", .var 0, .var 1],
    [natListCode first, natListCode second]
  inst_simp at unfolded
  exact (unfolded : Reduces pureTheoryExplicit _ _).trans (cmpset_reduces first second)

/-! ## Sublevels -/

/-- **`cmpS` compares sublevels.** -/
theorem cmpS_reduces (first second : Sublevel) :
    Reduces pureTheoryExplicit (ap "cmpS" [sublevelCode first, sublevelCode second])
      (cmpCode (cmpSub first second)) := by
  cases first with
  | cst guard constant =>
      cases second with
      | var guard' index' offset' =>
          have computed := eval_step 1,
            ap "cmpS" [ap "cst" [.var 0, .var 1], ap "var" [.var 2, .var 3, .var 4]], .con "lt",
            [natListCode guard, numeral constant, natListCode guard', numeral index', numeral offset']
          inst_simp at computed
          simpa [sublevelCode, cmpSub, cmpCode, ap, apT] using computed
      | cst guard' constant' =>
          have computed := eval_step 1,
            ap "cmpS" [ap "cst" [.var 0, .var 1], ap "cst" [.var 2, .var 3]],
            ap "case" [.con "C_code", ap "cmpG" [.var 0, .var 2], .con "lt",
              ap "cmpN" [.var 1, .var 3], .con "gt"],
            [natListCode guard, numeral constant, natListCode guard', numeral constant']
          inst_simp at computed
          refine (computed : Reduces pureTheoryExplicit _ _).trans
            (reduces_case_eval (.con "C_code") (cmpG_reduces guard guard') ?_ ?_ ?_)
          · intro h; simp [cmpSub, h, cmpCode, Relation.ReflTransGen.refl]
          · intro h; simp only [cmpSub, h]; exact cmpN_reduces constant constant'
          · intro h; simp [cmpSub, h, cmpCode, Relation.ReflTransGen.refl]
  | var guard index offset =>
      cases second with
      | cst guard' constant' =>
          have computed := eval_step 1,
            ap "cmpS" [ap "var" [.var 0, .var 1, .var 2], ap "cst" [.var 3, .var 4]], .con "gt",
            [natListCode guard, numeral index, numeral offset, natListCode guard', numeral constant']
          inst_simp at computed
          simpa [sublevelCode, cmpSub, cmpCode, ap, apT] using computed
      | var guard' index' offset' =>
          have computed := eval_step 1,
            ap "cmpS" [ap "var" [.var 0, .var 1, .var 2], ap "var" [.var 3, .var 4, .var 5]],
            ap "case" [.con "C_code", ap "cmpG" [.var 0, .var 3], .con "lt",
              ap "case" [.con "C_code", ap "cmpN" [.var 1, .var 4], .con "lt",
                ap "cmpN" [.var 2, .var 5], .con "gt"], .con "gt"],
            [natListCode guard, numeral index, numeral offset, natListCode guard', numeral index',
              numeral offset']
          inst_simp at computed
          refine (computed : Reduces pureTheoryExplicit _ _).trans
            (reduces_case_eval (.con "C_code") (cmpG_reduces guard guard') ?_ ?_ ?_)
          · intro h; simp [cmpSub, h, cmpCode, Relation.ReflTransGen.refl]
          · intro h
            simp only [cmpSub, h]
            refine reduces_case_eval (.con "C_code") (cmpN_reduces index index') ?_ ?_ ?_
            · intro h'; simp [h', cmpCode, Relation.ReflTransGen.refl]
            · intro h'; simp only [h']; exact cmpN_reduces offset offset'
            · intro h'; simp [h', cmpCode, Relation.ReflTransGen.refl]
          · intro h; simp [cmpSub, h, cmpCode, Relation.ReflTransGen.refl]

/-- **`leS` tests dominance of sublevels.** -/
theorem leS_reduces (first second : Sublevel) :
    Reduces pureTheoryExplicit (ap "leS" [sublevelCode first, sublevelCode second])
      (boolCode (leSub first second)) := by
  cases first with
  | var guard index offset =>
      cases second with
      | cst guard' constant' =>
          have computed := eval_step 1,
            ap "leS" [ap "var" [.var 0, .var 1, .var 2], ap "cst" [.var 3, .var 4]], .con "false",
            [natListCode guard, numeral index, numeral offset, natListCode guard', numeral constant']
          inst_simp at computed
          simpa [sublevelCode, leSub, boolCode, ap, apT] using computed
      | var guard' index' offset' =>
          have computed := eval_step 1,
            ap "leS" [ap "var" [.var 0, .var 1, .var 2], ap "var" [.var 3, .var 4, .var 5]],
            ap "and" [ap "incl" [.con "N_code", .con "cmpN", .var 3, .var 0],
              ap "and" [ap "eqN" [.var 1, .var 4], ap "leN" [.var 2, .var 5]]],
            [natListCode guard, numeral index, numeral offset, natListCode guard', numeral index',
              numeral offset']
          inst_simp at computed
          exact (by simpa [sublevelCode, ap, apT] using computed : Reduces pureTheoryExplicit _ _).trans
            (reduces_and_eval (incl_reduces guard' guard)
              (reduces_and_eval (eqN_reduces index index') (leN_reduces offset offset')))
  | cst guard constant =>
      cases second with
      | cst guard' constant' =>
          have computed := eval_step 1,
            ap "leS" [ap "cst" [.var 0, .var 1], ap "cst" [.var 2, .var 3]],
            ap "and" [ap "incl" [.con "N_code", .con "cmpN", .var 2, .var 0],
              ap "leN" [.var 1, .var 3]],
            [natListCode guard, numeral constant, natListCode guard', numeral constant']
          inst_simp at computed
          exact (by simpa [sublevelCode, ap, apT] using computed : Reduces pureTheoryExplicit _ _).trans
            (reduces_and_eval (incl_reduces guard' guard) (leN_reduces constant constant'))
      | var guard' index' offset' =>
          have computed := eval_step 1,
            ap "leS" [ap "cst" [.var 0, .var 1], ap "var" [.var 2, .var 3, .var 4]],
            ap "and" [ap "incl" [.con "N_code", .con "cmpN", .var 2, .var 0],
              ap "leN" [.var 1, ap "s" [.var 4]]],
            [natListCode guard, numeral constant, natListCode guard', numeral index', numeral offset']
          inst_simp at computed
          exact (computed : Reduces pureTheoryExplicit _ _).trans
            (reduces_and_eval (incl_reduces guard' guard)
              (leN_reduces constant (offset' + 1) :
                Reduces pureTheoryExplicit (ap "leN" [numeral constant, ap "s" [numeral offset']]) _))

theorem guard_reduces (sublevel : Sublevel) :
    Reduces pureTheoryExplicit (ap "guard" [sublevelCode sublevel]) (natListCode (guardOfSub sublevel)) := by
  cases sublevel with
  | cst guard constant =>
      have computed := eval_step 1, ap "guard" [ap "cst" [.var 0, .var 1]], .var 0,
        [natListCode guard, numeral constant]
      inst_simp at computed
      simpa [sublevelCode, guardOfSub, ap, apT] using computed
  | var guard index offset =>
      have computed := eval_step 1, ap "guard" [ap "var" [.var 0, .var 1, .var 2]], .var 0,
        [natListCode guard, numeral index, numeral offset]
      inst_simp at computed
      simpa [sublevelCode, guardOfSub, ap, apT] using computed

/-- **`addguard` extends the guard.** -/
theorem addguard_reduces (first second : Sublevel) :
    Reduces pureTheoryExplicit (ap "addguard" [sublevelCode first, sublevelCode second])
      (sublevelCode (addguardSub first second)) := by
  cases first with
  | cst guard constant =>
      have computed := eval_step 1, ap "addguard" [ap "cst" [.var 0, .var 1], .var 2],
        ap "cst" [ap "union" [.con "N_code", .con "cmpN", .var 0, ap "guard" [.var 2]], .var 1],
        [natListCode guard, numeral constant, sublevelCode second]
      inst_simp at computed
      have hguard := (Reduces.app .refl (guard_reduces second)).trans
        (union_reduces guard (guardOfSub second))
      exact (computed : Reduces pureTheoryExplicit _ _).trans
        (Reduces.app (Reduces.app .refl hguard) .refl)
  | var guard index offset =>
      have computed := eval_step 1, ap "addguard" [ap "var" [.var 0, .var 1, .var 2], .var 3],
        ap "var" [ap "union" [.con "N_code", .con "cmpN", .var 0, ap "guard" [.var 3]], .var 1, .var 2],
        [natListCode guard, numeral index, numeral offset, sublevelCode second]
      inst_simp at computed
      have hguard := (Reduces.app .refl (guard_reduces second)).trans
        (union_reduces guard (guardOfSub second))
      exact (computed : Reduces pureTheoryExplicit _ _).trans
        (Reduces.app (Reduces.app (Reduces.app .refl hguard) .refl) .refl)

theorem incr_reduces (sublevel : Sublevel) :
    Reduces pureTheoryExplicit (ap "incr" [sublevelCode sublevel]) (sublevelCode (incrSub sublevel)) := by
  cases sublevel with
  | cst guard constant =>
      have computed := eval_step 1, ap "incr" [ap "cst" [.var 0, .var 1]],
        ap "cst" [.var 0, ap "s" [.var 1]], [natListCode guard, numeral constant]
      inst_simp at computed
      simpa [sublevelCode, incrSub, numeral, ap, apT] using computed
  | var guard index offset =>
      have computed := eval_step 1, ap "incr" [ap "var" [.var 0, .var 1, .var 2]],
        ap "var" [.var 0, .var 1, ap "s" [.var 2]],
        [natListCode guard, numeral index, numeral offset]
      inst_simp at computed
      simpa [sublevelCode, incrSub, numeral, ap, apT] using computed

/-! ## Sets of sublevels -/

/-- `add` on sorted sets of sublevels. -/
theorem insertSub_reduces (sublevel : Sublevel) (set : List Sublevel) :
    Reduces pureTheoryExplicit (ap "add" [.con "S_code", .con "cmpS", sublevelCode sublevel, setCode set])
      (setCode (insertSorted cmpSub sublevel set)) :=
  insert_reduces (.con "S_code") (.con "cmpS") sublevelCode setCode cmpSub .con .con sublevelCode_closed
    setCode_closed rfl (fun _ _ => rfl) (fun first second => by
      simpa [ap, apT] using cmpS_reduces first second) sublevel set

/-- `Incr` increments every sublevel. -/
theorem Incr_reduces :
    ∀ set : List Sublevel,
      Reduces pureTheoryExplicit (ap "Incr" [setCode set]) (setCode (set.map incrSub))
  | [] => reducesPure_of_evaluate (fuel := 1) (by decide +kernel)
  | head :: rest => by
      have computed := eval_step 1, ap "Incr" [ap "cons" [.con "S_code", .var 0, .var 1]],
        ap "cons" [.con "S_code", ap "incr" [.var 0], ap "Incr" [.var 1]],
        [sublevelCode head, setCode rest]
      inst_simp at computed
      exact (computed : Reduces pureTheoryExplicit (ap "Incr" [setCode (head :: rest)]) _).trans
        (Reduces.app (Reduces.app .refl (incr_reduces head)) (Incr_reduces rest))

/-- **`Add`, corrected, computes `addSub`.** -/
theorem Add_reduces (sublevel : Sublevel) :
    ∀ set : List Sublevel,
      Reduces pureTheoryExplicit (ap "Add" [sublevelCode sublevel, setCode set])
        (setCode (addSub sublevel set))
  | [] => by
      have computed := eval_step 1, ap "Add" [.var 0, ap "nil" [.con "S_code"]],
        ap "cons" [.con "S_code", .var 0, ap "nil" [.con "S_code"]], [sublevelCode sublevel]
      inst_simp at computed
      exact computed
  | head :: rest => by
      have computed := eval_step 1,
        ap "Add" [.var 0, ap "cons" [.con "S_code", .var 1, .var 2]],
        ap "if" [ap "set" [.con "S_code"], ap "leS" [.var 0, .var 1],
          ap "cons" [.con "S_code", .var 1, .var 2],
          ap "if" [ap "set" [.con "S_code"], ap "leS" [.var 1, .var 0], ap "Add" [.var 0, .var 2],
            ap "add" [.con "S_code", .con "cmpS", .var 1, ap "Add" [.var 0, .var 2]]]],
        [sublevelCode sublevel, sublevelCode head, setCode rest]
      inst_simp at computed
      refine (computed : Reduces pureTheoryExplicit (ap "Add" [sublevelCode sublevel, setCode (head :: rest)])
        _).trans ?_
      refine reduces_if_eval (ap "set" [.con "S_code"]) (leS_reduces sublevel head) ?_ ?_
      · intro h; simp only [addSub, h, if_true]; exact .refl
      · intro h
        refine reduces_if_eval (ap "set" [.con "S_code"]) (leS_reduces head sublevel) ?_ ?_
        · intro h'; simp only [addSub, h, h', Bool.false_eq_true, if_false, if_true]
          exact Add_reduces sublevel rest
        · intro h'; simp only [addSub, h, h', Bool.false_eq_true, if_false]
          exact (Reduces.app .refl (Add_reduces sublevel rest)).trans
            (insertSub_reduces head (addSub sublevel rest))

/-- **Generic adequacy of `fold`** over any `nil`/`cons`-encoded list and closed step function. -/
theorem fold_reduces {α β : Type} (typeCode resCode stepCode : Term)
    (elemCode : α → Term) (listCode : List α → Term) (accCode : β → Term)
    (stepFn : α → β → β)
    (typeClosed : Closed typeCode) (resClosed : Closed resCode) (stepClosed : Closed stepCode)
    (elemClosed : ∀ a, Closed (elemCode a)) (listClosed : ∀ l, Closed (listCode l))
    (accClosed : ∀ b, Closed (accCode b))
    (listNil : listCode [] = ap "nil" [typeCode])
    (listCons : ∀ h t, listCode (h :: t) = ap "cons" [typeCode, elemCode h, listCode t])
    (stepRed : ∀ a b,
      Reduces pureTheoryExplicit (apT stepCode [elemCode a, accCode b]) (accCode (stepFn a b))) :
    ∀ (list : List α) (acc : β),
      Reduces pureTheoryExplicit
        (ap "fold" [typeCode, resCode, stepCode, listCode list, accCode acc])
        (accCode (list.foldl (fun acc' a => stepFn a acc') acc))
  | [], acc => by
      have computed := reducesPure_step
        (skeleton := ap "fold" [.var 0, .var 1, .var 2, ap "nil" [.var 0], .var 3])
        (result := .var 3) (fuel := 1) (by decide +kernel)
        [typeCode, resCode, stepCode, accCode acc]
        (by simp [typeClosed, resClosed, stepClosed, accClosed]) rfl rfl
      inst_simp at computed
      rw [listNil]
      simpa [ap, apT] using computed
  | head :: rest, acc => by
      have computed := reducesPure_step
        (skeleton := ap "fold" [.var 0, .var 1, .var 2, ap "cons" [.var 0, .var 3, .var 4], .var 5])
        (result := ap "fold" [.var 0, .var 1, .var 2, .var 4, apT (.var 2) [.var 3, .var 5]])
        (fuel := 1) (by decide +kernel)
        [typeCode, resCode, stepCode, elemCode head, listCode rest, accCode acc]
        (by simp [typeClosed, resClosed, stepClosed, elemClosed, listClosed, accClosed]) rfl rfl
      inst_simp at computed
      rw [listCons]
      exact (by simpa [ap, apT] using computed : Reduces pureTheoryExplicit _ _).trans
        ((Reduces.app .refl (stepRed head acc)).trans
          (fold_reduces typeCode resCode stepCode elemCode listCode accCode stepFn
            typeClosed resClosed stepClosed elemClosed listClosed accClosed
            listNil listCons stepRed rest (stepFn head acc)))

/-- **`fold … Add` inserts the elements of the first set into the second.** -/
theorem foldAdd_reduces :
    ∀ first second : List Sublevel,
      Reduces pureTheoryExplicit
        (ap "fold" [.con "S_code", ap "set" [.con "S_code"], .con "Add", setCode first, setCode second])
        (setCode (maxSet first second)) :=
  fold_reduces (.con "S_code") (ap "set" [.con "S_code"]) (.con "Add")
    sublevelCode setCode setCode addSub .con (.app .con .con) .con
    sublevelCode_closed setCode_closed setCode_closed rfl (fun _ _ => rfl) Add_reduces

/-- `fold … (Addguard u)` inserts `addguard u v` for every `v`. -/
theorem foldAddguard_reduces (sublevel : Sublevel) :
    ∀ set accumulated : List Sublevel,
      Reduces pureTheoryExplicit
        (ap "fold" [.con "S_code", ap "set" [.con "S_code"], ap "Addguard" [sublevelCode sublevel],
          setCode set, setCode accumulated])
        (setCode (set.foldl (fun accumulated' other => addSub (addguardSub sublevel other) accumulated')
          accumulated)) :=
  fold_reduces (.con "S_code") (ap "set" [.con "S_code"]) (ap "Addguard" [sublevelCode sublevel])
    sublevelCode setCode setCode (fun other acc => addSub (addguardSub sublevel other) acc)
    .con (.app .con .con) (.app .con (sublevelCode_closed sublevel))
    sublevelCode_closed setCode_closed setCode_closed rfl (fun _ _ => rfl)
    (fun other acc => by
      have unfolded := eval_step 3, ap "Addguard" [.var 0, .var 1, .var 2],
        ap "Add" [ap "addguard" [.var 0, .var 1], .var 2],
        [sublevelCode sublevel, sublevelCode other, setCode acc]
      inst_simp at unfolded
      exact (by simpa [ap, apT] using unfolded : Reduces pureTheoryExplicit _ _).trans
        ((Reduces.app (Reduces.app .refl (addguard_reduces sublevel other)) .refl).trans
          (Add_reduces _ _)))

/-- `fold … (FoldAddguard F)` computes `guardedSet`. -/
theorem foldFoldAddguard_reduces (guards : List Sublevel) :
    ∀ set accumulated : List Sublevel,
      Reduces pureTheoryExplicit
        (ap "fold" [.con "S_code", ap "set" [.con "S_code"], ap "FoldAddguard" [setCode guards],
          setCode set, setCode accumulated])
        (setCode (guardedSet set guards accumulated)) :=
  fold_reduces (.con "S_code") (ap "set" [.con "S_code"]) (ap "FoldAddguard" [setCode guards])
    sublevelCode setCode setCode
    (fun element acc => guards.foldl (fun acc' other => addSub (addguardSub element other) acc') acc)
    .con (.app .con .con) (.app .con (setCode_closed guards))
    sublevelCode_closed setCode_closed setCode_closed rfl (fun _ _ => rfl)
    (fun element acc => by
      have unfolded := eval_step 4, ap "FoldAddguard" [.var 0, .var 1, .var 2],
        ap "fold" [.con "S_code", ap "set" [.con "S_code"], ap "Addguard" [.var 1], .var 0, .var 2],
        [setCode guards, sublevelCode element, setCode acc]
      inst_simp at unfolded
      exact (by simpa [ap, apT] using unfolded : Reduces pureTheoryExplicit _ _).trans
        (foldAddguard_reduces element guards acc))

/-! ## Levels -/

theorem succ_reduces (set : List Sublevel) :
    Reduces pureTheoryExplicit (succ (normalCode set)) (normalCode (succSet set)) := by
  have computed := eval_step 1, succ (ap "Max" [.var 0]),
    ap "Max" [ap "Add" [ap "cst" [ap "nil" [.con "N_code"], ap "s" [zeroN]], ap "Incr" [.var 0]]],
    [setCode set]
  simp only [succ, zeroN] at computed
  inst_simp at computed
  exact (computed : Reduces pureTheoryExplicit (succ (normalCode set)) _).trans
    ((Reduces.app .refl (Reduces.app .refl (Incr_reduces set))).trans
      (Reduces.app .refl (Add_reduces (.cst [] 1) (set.map incrSub))))

theorem max_reduces (first second : List Sublevel) :
    Reduces pureTheoryExplicit (ap "max" [normalCode first, normalCode second])
      (normalCode (maxSet first second)) := by
  have computed := eval_step 2, ap "max" [ap "Max" [.var 0], ap "Max" [.var 1]],
    ap "Max" [ap "fold" [.con "S_code", ap "set" [.con "S_code"], .con "Add", .var 0, .var 1]],
    [setCode first, setCode second]
  inst_simp at computed
  exact (computed : Reduces pureTheoryExplicit (ap "max" [normalCode first, normalCode second]) _).trans
    (Reduces.app .refl (foldAdd_reduces first second))

theorem imax_reduces (first second : List Sublevel) :
    Reduces pureTheoryExplicit (imax (normalCode first) (normalCode second))
      (normalCode (imaxSet first second)) := by
  cases second with
  | nil =>
      have computed := eval_step 1,
        imax (ap "Max" [.var 0]) (ap "Max" [ap "nil" [.con "S_code"]]),
        ap "Max" [ap "nil" [.con "S_code"]], [setCode first]
      simp only [imax] at computed
      inst_simp at computed
      exact computed
  | cons head rest =>
      have computed := eval_step 2,
        imax (ap "Max" [.var 0]) (ap "Max" [ap "cons" [.con "S_code", .var 1, .var 2]]),
        ap "Max" [ap "fold" [.con "S_code", ap "set" [.con "S_code"],
          ap "FoldAddguard" [ap "cons" [.con "S_code", .var 1, .var 2]], .var 0,
          ap "cons" [.con "S_code", .var 1, .var 2]]],
        [setCode first, sublevelCode head, setCode rest]
      simp only [imax] at computed
      inst_simp at computed
      exact (computed : Reduces pureTheoryExplicit (imax (normalCode first) (normalCode (head :: rest))) _).trans
        (Reduces.app .refl (foldFoldAddguard_reduces (head :: rest) first (head :: rest)))

/-- **The normalization theorem for level codes**: for every level, with any
level variables, its code reduces to the code of `normalSet`. -/
theorem code_reduces_normalSet :
    ∀ level : LeanLevel, Reduces pureTheoryExplicit (code level) (normalCode (normalSet level))
  | .zero => zero_reduces_pureExplicit
  | .succ level => (Reduces.app .refl (code_reduces_normalSet level)).trans (succ_reduces _)
  | .max first second =>
      (Reduces.app (Reduces.app .refl (code_reduces_normalSet first)) (code_reduces_normalSet second)).trans
        (max_reduces _ _)
  | .imax first second =>
      (Reduces.app (Reduces.app .refl (code_reduces_normalSet first)) (code_reduces_normalSet second)).trans
        (imax_reduces _ _)
  | .param _ => .refl

/-! ## Conversion of level codes is equality of the computed sets -/

/-- The constants of codes of sets of sublevels. -/
def setConstructors : List String := levelConstructors ++ ["var"]

/-- A theory given by a signature and rules defines none of the constants of
the codes of sets, when none of them has a body or heads a rule. -/
theorem setConstructors_rigid {signature : Sig} {rules : List RewriteRule}
    (checked : ∀ name ∈ setConstructors, lookupBody signature name = none ∧
      rules.all (fun rule => headConst rule.lhs != some name) = true) :
    ∀ name ∈ setConstructors, ¬ (Theory.ofSig signature rules).Defines name := by
  intro name member defines
  obtain ⟨undefined, unheaded⟩ := checked name member
  rcases defines with defined | ⟨rule, ruleMember, head⟩
  · exact defined undefined
  · have absent := List.all_eq_true.mp unheaded rule ruleMember
    simp [head] at absent

theorem numeral_setConstructors (count : Nat) :
    ∀ name ∈ constantsOf (numeral count), name ∈ setConstructors := fun name member =>
  List.mem_append_left _ (numeral_constants count name member)

/-- Generic constructor-membership bound for a `nil`/`cons`-encoded list. -/
theorem listCode_constants {α : Type} {typeName : String} {elemCode : α → Term}
    {enc : List α → Term} (typeMem : typeName ∈ setConstructors)
    (elemMem : ∀ a, ∀ name ∈ constantsOf (elemCode a), name ∈ setConstructors)
    (hNil : enc [] = ap "nil" [.con typeName])
    (hCons : ∀ h t, enc (h :: t) = ap "cons" [.con typeName, elemCode h, enc t]) :
    ∀ (list : List α), ∀ name ∈ constantsOf (enc list), name ∈ setConstructors
  | [], name, member => by
      rw [hNil] at member
      simp only [ap, apT, List.foldl, constantsOf, List.mem_append, List.mem_singleton] at member
      rcases member with rfl | rfl
      · simp [setConstructors, levelConstructors]
      · exact typeMem
  | head :: rest, name, member => by
      rw [hCons] at member
      simp only [ap, apT, List.foldl, constantsOf, List.mem_append, List.mem_singleton] at member
      rcases member with ((rfl | rfl) | inner) | inner
      · simp [setConstructors, levelConstructors]
      · exact typeMem
      · exact elemMem head name inner
      · exact listCode_constants typeMem elemMem hNil hCons rest name inner

theorem natListCode_constants : ∀ (list : List Nat), ∀ name ∈ constantsOf (natListCode list),
    name ∈ setConstructors :=
  listCode_constants (by simp [setConstructors, levelConstructors]) numeral_setConstructors
    rfl (fun _ _ => rfl)

theorem sublevelCode_constants : ∀ (sublevel : Sublevel), ∀ name ∈ constantsOf (sublevelCode sublevel),
    name ∈ setConstructors
  | .cst guard constant, name, member => by
      simp only [sublevelCode, ap, apT, List.foldl, constantsOf, List.mem_append, List.mem_singleton] at member
      rcases member with (rfl | inner) | inner
      · simp [setConstructors, levelConstructors]
      · exact natListCode_constants guard name inner
      · exact numeral_setConstructors constant name inner
  | .var guard index offset, name, member => by
      simp only [sublevelCode, ap, apT, List.foldl, constantsOf, List.mem_append, List.mem_singleton] at member
      rcases member with ((rfl | inner) | inner) | inner
      · simp [setConstructors]
      · exact natListCode_constants guard name inner
      · exact numeral_setConstructors index name inner
      · exact numeral_setConstructors offset name inner

theorem setCode_constants : ∀ (set : List Sublevel), ∀ name ∈ constantsOf (setCode set),
    name ∈ setConstructors :=
  listCode_constants (by simp [setConstructors, levelConstructors]) sublevelCode_constants
    rfl (fun _ _ => rfl)

/-- Generic flatness (`flatBelow 0`) for a `nil`/`cons`-encoded list. -/
theorem listCode_flat {α : Type} {typeName : String} {elemCode : α → Term}
    {enc : List α → Term} (elemFlat : ∀ a, flatBelow 0 (elemCode a) = true)
    (hNil : enc [] = ap "nil" [.con typeName])
    (hCons : ∀ h t, enc (h :: t) = ap "cons" [.con typeName, elemCode h, enc t]) :
    ∀ list : List α, flatBelow 0 (enc list) = true
  | [] => by rw [hNil]; rfl
  | head :: rest => by
      rw [hCons]
      simp [ap, apT, flatBelow, elemFlat head, listCode_flat elemFlat hNil hCons rest]

theorem natListCode_flat : ∀ list : List Nat, flatBelow 0 (natListCode list) = true :=
  listCode_flat numeral_flat rfl (fun _ _ => rfl)

theorem sublevelCode_flat : ∀ sublevel : Sublevel, flatBelow 0 (sublevelCode sublevel) = true
  | .cst _ _ | .var _ _ _ => by simp [sublevelCode, ap, apT, flatBelow, numeral_flat, natListCode_flat]

theorem setCode_flat : ∀ set : List Sublevel, flatBelow 0 (setCode set) = true :=
  listCode_flat sublevelCode_flat rfl (fun _ _ => rfl)

/-- **The code of every set of sublevels is normal**, in every theory with
headed rules that defines none of its constants. -/
theorem normalCode_normal {theory : Theory} (headed : theory.Headed)
    (rigid : ∀ name ∈ setConstructors, ¬ theory.Defines name) (set : List Sublevel) :
    IsNormal (Step theory) (normalCode set) := by
  refine normal_of_rigidConstants headed _ ?_ ?_
  · simp [normalCode, ap, apT, flatBelow, setCode_flat]
  · intro name member
    apply rigid
    simp only [normalCode, ap, apT, List.foldl, constantsOf, List.mem_append, List.mem_singleton] at member
    rcases member with rfl | inner
    · simp [setConstructors, levelConstructors]
    · exact setCode_constants set name inner

/-- Generic injectivity of a `nil`/`cons`-encoded list. -/
theorem listCode_injective {α : Type} {typeCode : Term} {elemCode : α → Term}
    {enc : List α → Term} (elemInj : ∀ {a b}, elemCode a = elemCode b → a = b)
    (hNil : enc [] = ap "nil" [typeCode])
    (hCons : ∀ h t, enc (h :: t) = ap "cons" [typeCode, elemCode h, enc t]) :
    ∀ {first second : List α}, enc first = enc second → first = second
  | [], [], _ => rfl
  | [], _ :: _, same => by rw [hNil, hCons] at same; simp [ap, apT] at same
  | _ :: _, [], same => by rw [hNil, hCons] at same; simp [ap, apT] at same
  | head :: rest, head' :: rest', same => by
      rw [hCons, hCons] at same
      simp only [ap, apT, List.foldl, Term.app.injEq, true_and] at same
      rw [elemInj same.1, listCode_injective elemInj hNil hCons same.2]

theorem natListCode_injective : ∀ {first second : List Nat}, natListCode first = natListCode second →
    first = second :=
  listCode_injective numeral_injective rfl (fun _ _ => rfl)

theorem sublevelCode_injective : ∀ {first second : Sublevel}, sublevelCode first = sublevelCode second →
    first = second
  | .cst _ _, .cst _ _, same => by
      simp only [sublevelCode, ap, apT, List.foldl, Term.app.injEq, true_and] at same
      rw [natListCode_injective same.1, numeral_injective same.2]
  | .var _ _ _, .var _ _ _, same => by
      simp only [sublevelCode, ap, apT, List.foldl, Term.app.injEq, true_and] at same
      rw [natListCode_injective same.1.1, numeral_injective same.1.2, numeral_injective same.2]
  | .cst _ _, .var _ _ _, same | .var _ _ _, .cst _ _, same => by simp [sublevelCode, ap, apT] at same

theorem setCode_injective : ∀ {first second : List Sublevel}, setCode first = setCode second →
    first = second :=
  listCode_injective sublevelCode_injective rfl (fun _ _ => rfl)

theorem normalCode_injective {first second : List Sublevel} (same : normalCode first = normalCode second) :
    first = second := by
  simp only [normalCode, ap, apT, List.foldl, Term.app.injEq, true_and] at same
  exact setCode_injective same

/-- **The conversion of the theory, on level codes, is equality of the
computed sets**, for all levels, with any level variables. -/
theorem conv_code_iff_normalSet {first second : LeanLevel} :
    Conv leanTheoryExplicit (code first) (code second) ↔ normalSet first = normalSet second := by
  have rigid : ∀ name ∈ setConstructors, ¬ leanTheoryExplicit.Defines name :=
    setConstructors_rigid (by decide +kernel)
  constructor
  · intro convertible
    by_contra distinct
    exact not_conv_of_normal leanTheoryExplicit_confluent
      (normalCode_normal leanTheoryExplicit_headed rigid _)
      (normalCode_normal leanTheoryExplicit_headed rigid _)
      (fun same => distinct (normalCode_injective same))
      (.trans _ _ _ (.symm _ _ ((code_reduces_normalSet first).mono pureTheoryExplicit_extends).conv)
        (.trans _ _ _ convertible ((code_reduces_normalSet second).mono pureTheoryExplicit_extends).conv))
  · intro same
    exact Joinable.conv ⟨_, (code_reduces_normalSet first).mono pureTheoryExplicit_extends,
      same ▸ (code_reduces_normalSet second).mono pureTheoryExplicit_extends⟩

#print axioms cmpS_reduces
#print axioms leS_reduces
#print axioms addguard_reduces
#print axioms Add_reduces
#print axioms fold_reduces
#print axioms code_reduces_normalSet
#print axioms normalCode_normal
#print axioms normalCode_injective
#print axioms conv_code_iff_normalSet

end Mettapedia.GSLT.Dedukti.LeanMinus
