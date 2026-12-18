module

public import Std.Data.String.ToNat
public import Mettapedia.GSLT.Compilation.Correctness.FilteredJudgments
public import Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
meta import Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
meta import Mettapedia.GSLT.Compilation.Correctness.FilteredJudgments

/-!
# Finite support of Lean's hypothetical judgment reader

A level or expression pattern inspects finitely many formal assignments.
This includes the function variable in an application under a binder.
The finite assignment theorem therefore applies to inference blocks
in the Lean term model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

open Lean4Lean
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.GSLT.Compilation.Correctness
open LeanHypothetical
open FiniteAssignments (Near)

theorem one (a : Assign LVal) (x : String) : Near a (fun b => b x = a x) :=
  ⟨[x],fun _ agree => agree x (List.mem_singleton_self _)⟩

theorem level (a : Assign LVal) (p : Pattern) :
    Near a (fun b => readLevel b p = readLevel a p) := by
  fun_induction readLevel a p with
  | case1 x => exact (one a x).map fun b h => by simp only [readLevel,formalL,h]
  | case2 label h => exact Near.of_all fun _ => by simp only [readLevel,h]
  | case3 label l h ih =>
    exact ih.map fun b hl => by simp only [readLevel,h,hl]
  | case4 label l m h ih1 ih2 | case5 label l m h ih1 ih2 =>
    exact (ih1.and ih2).map fun b ⟨hl,hm⟩ => by simp only [readLevel,h,hl,hm]
  | case6 label args h1 h2 h3 h4 =>
    exact Near.of_all fun _ => by rw [readLevel] <;> assumption
  | case7 t h1 h2 => exact Near.of_all fun _ => by cases t <;> simp_all [readLevel]

theorem expr (a : Assign LVal) (scope : List String) (p : Pattern) :
    Near a (fun b => readExpr b scope p = readExpr a scope p) := by
  fun_induction readExpr a scope p with
  | case1 scope x i h => exact Near.of_all fun _ => by simp only [readExpr,h]
  | case2 scope x h => exact (one a x).map fun b h' => by simp only [readExpr,h,formalE,h']
  | case3 scope label l h =>
    exact (level a l).map fun b hl => by simp only [readExpr,h,hl]
  | case4 scope label f x h ih1 ih2
  | case5 scope label f _ x h ih1 ih2
  | case6 scope label f _ x h ih1 ih2 =>
    exact (ih1.and ih2).map fun b ⟨hf,hx⟩ => by simp only [readExpr,h,hf,hx]
  | case7 scope label x t h ih =>
    exact ((one a x).and ih).map fun b ⟨hx,ht⟩ => by simp only [readExpr,h,formal1,hx,ht]
  | case8 scope label args h1 h2 h3 h4 h5 =>
    exact Near.of_all fun _ => by rw [readExpr] <;> assumption
  | case9 scope t h1 h2 => exact Near.of_all fun _ => by cases t <;> simp_all [readExpr]

theorem finitary : FiniteAssignments.Finitary model := by
  intro t scope a p
  refine ((level a p).and (expr a scope p)).map ?_
  rintro b ⟨hl,he⟩
  change LeanHypothetical.read t scope b p = LeanHypothetical.read t scope a p
  simp only [LeanHypothetical.read,hl,he]

#print axioms finitary

/-! A scheduling code for proposed terms. Variables and abstractions remain
variables and abstractions. The reader and the calls operate on VExpr. -/
namespace Candidates

def name : Lean.Name → Pattern
  | .anonymous => ap "lean:anonymous" []
  | .str n s => ap "lean:str" [name n,ap s []]
  | .num n i => ap "lean:num" [name n,ap i.repr []]

def readName : Pattern → Lean.Name
  | .apply op [n,.apply s []] =>
    if op = "lean:str" then .str (readName n) s
    else .num (readName n) (s.toNat?.getD 0)
  | _ => .anonymous

theorem name_roundtrip (n : Lean.Name) : readName (name n) = n := by
  induction n <;> simp [name,readName,ap,Nat.toNat?_repr, *]

def universeTerm : VLevel → Pattern
  | .zero => ap "lean:zero" []
  | .param i => ap "lean:param" [ap i.repr []]
  | .succ u => ap "lean:succ" [universeTerm u]
  | .max u v => ap "lean:max" [universeTerm u,universeTerm v]
  | .imax u v => ap "lean:imax" [universeTerm u,universeTerm v]

def universeAt : Pattern → VLevel
  | .apply op [u] =>
    if op = "lean:succ" then .succ (universeAt u)
    else match u with | .apply s [] => .param (s.toNat?.getD 0) | _ => .zero
  | .apply op [u,v] =>
    if op = "lean:max" then .max (universeAt u) (universeAt v)
    else .imax (universeAt u) (universeAt v)
  | _ => .zero

theorem level_roundtrip (u : VLevel) : universeAt (universeTerm u) = u := by
  induction u <;> simp [universeAt,universeTerm,ap,Nat.toNat?_repr, *]

def term : VExpr → Pattern
  | .bvar i => .bvar i
  | .sort u => ap "lean:sort" [universeTerm u]
  | .const n us => ap "lean:const" [name n,.collection .vec (us.map universeTerm) none]
  | .app f x => ap "lean:app" [term f,term x]
  | .lam a b => ap "lean:lam" [term a,.lambda none (term b)]
  | .forallE a b => ap "lean:pi" [term a,.lambda none (term b)]

def termAt : Pattern → VExpr
  | .bvar i => .bvar i
  | .apply _ [u] => .sort (universeAt u)
  | .apply op [x,y] =>
    if op = "lean:app" then .app (termAt x) (termAt y)
    else match y with
      | .collection .vec us none => .const (readName x) (us.map universeAt)
      | .lambda _ b =>
        if op = "lean:lam" then .lam (termAt x) (termAt b)
        else .forallE (termAt x) (termAt b)
      | _ => .bvar 0
  | _ => .bvar 0

theorem term_roundtrip (e : VExpr) : termAt (term e) = e := by
  induction e with
  | bvar => rfl
  | sort => simp [term,termAt,ap,level_roundtrip]
  | const =>
    simp [term,termAt,ap,name_roundtrip,Function.comp_def,level_roundtrip]
  | app f x ih jh =>
    change termAt (.apply "lean:app" [term f,term x]) = _
    rw [termAt,ite_eq_left rfl,ih,jh]
    all_goals cases x <;> simp [term,ap]
  | lam a b ih jh | forallE a b ih jh =>
    simp [term,termAt,ap,ih,jh]

def code : LVal → Pattern ⊕ Pattern
  | .expr e => .inl (term e)
  | .level l => .inr (universeTerm l)

def value : Pattern ⊕ Pattern → LVal
  | .inl e => .expr (termAt e)
  | .inr l => .level (universeAt l)

theorem roundtrip (v : LVal) : value (code v) = v := by
  cases v <;> simp [value,code,level_roundtrip,term_roundtrip]

end Candidates

open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

local instance : Encodable model.Val :=
  Encodable.ofLeftInverse Candidates.code Candidates.value Candidates.roundtrip

local instance : DecidableEq model.Val := fun x y =>
  decidable_of_iff (Candidates.code x = Candidates.code y)
    (Function.LeftInverse.injective Candidates.roundtrip).eq_iff

def tests : InferenceSearch.Tests model :=
  InferenceSearch.discrete (M := model) (fun _ _ _ _ _ => id)

def search (declarations : List Declaration) (rules : List Inference)
    (p : InferenceSearch.Goal model declarations) :=
  FiniteAssignments.discover declarations rules tests finitary p

#print axioms Candidates.roundtrip
#print axioms search

/-- A finite collection of suggestions by type. The search also
visits all finite tables at their scheduled ranks. -/
def guided (declarations : List Declaration) (rules : List Inference)
    (hints : InferenceSearch.Propose model declarations)
    (p : InferenceSearch.Goal model declarations) :=
  FiniteAssignments.guided declarations rules tests finitary hints p

/-- Proof trees at an individual finite level of the same search. -/
def answers (declarations : List Declaration) (rules : List Inference)
    (hints : InferenceSearch.Propose model declarations)
    (n : Nat) (p : InferenceSearch.Goal model declarations) :=
  InferenceSearch.search tests declarations rules
    (FiniteAssignments.supplement declarations hints) n p

theorem checked (declarations : List Declaration) (rules : List Inference)
    (hints : InferenceSearch.Propose model declarations)
    (n : Nat) (p : InferenceSearch.Goal model declarations) (t)
    (mem : t ∈ answers declarations rules hints n p) :
    JudgmentCalls.returns (TelescopeCalls.Authored.compiled model declarations rules) p t :=
  InferenceSearch.sound tests declarations rules _ n p t mem

namespace Examples

def levelZero : Inference := ⟨"LevelZero",[],[],levelC (ap "lean:zero" []) (ap "lean:zero" [])⟩

def small : TypeExpr → List (Nat × LVal)
  | .base "Level" => [(0,.level .zero),(0,.level (.succ .zero))]
  | .base "Expr" => [(0,.expr (.bvar 0)),(0,.expr (.sort .zero))]
  | .arrow (.base "Expr") (.base "Expr") => [(1,.expr (.bvar 0)),(1,.expr (.sort .zero))]
  | _ => []

def assignments : List (String × TypeExpr) → List (Assign LVal)
  | [] => [fun _ => none]
  | (x,t) :: rest =>
    let tail := assignments rest
    (small t).flatMap fun v => tail.map fun a y => if y = x then some v else a y

def tryQuery (rules : List Inference) (j : LJ) (budget : Nat) :=
  (guided leanDecls rules (fun _ _ r => assignments r.context) ⟨(0 : ℕ),[],j⟩).run budget

def identityGoal : LJ :=
  let A := VExpr.sort .zero
  eqJ (.lam A (.bvar 0)) (.lam A (.bvar 0)) (.forallE A A)

#guard tryQuery (leanRows ++ [levelZero]) identityGoal 3
#guard !(tryQuery leanRows identityGoal 3)
#guard !(tryQuery (leanRows ++ [levelZero]) (lookupJ (.bvar 0) (.sort .zero)) 3)
#guard !(tryQuery (leanRows ++ [levelZero]) (levelJ .zero (.succ .zero)) 3)

open _root_.CategoryTheory
open Mettapedia.GSLT.Control.FilteredEvaluationSearch (Probe Cofinal)

/-- The rule for a lambda is in the common language. One extension
supplies variables, the other supplies sorts and their level fact. -/
def fragment (i : ℕ × ℕ) :=
  [lamRow] ++ (if i.1 = 0 then [] else [varRow]) ++
    (if i.2 = 0 then [] else [sortEqRow,levelZero])

theorem grows {i j : ℕ × ℕ} (f : i ⟶ j) : ∀ r ∈ fragment i, r ∈ fragment j := by
  have left : i.1 ≤ j.1 := leOfHom f.1
  have right : i.2 ≤ j.2 := leOfHom f.2
  intro r
  simp only [fragment,List.mem_append]
  rintro ((fixed | var) | sort)
  · exact .inl (.inl fixed)
  · split at var
    · cases var
    · exact .inl (.inr (by rw [ite_eq_right (by omega)]; exact var))
  · split at sort
    · cases sort
    · exact .inr (by rw [ite_eq_right (by omega)]; exact sort)

def joined := FilteredJudgments.Authored.inclusion model leanDecls fragment grows

def visits (n : Nat) : Option (Probe ((0,0) : ℕ × ℕ) (0,0)) :=
  let f : ((0,0) : ℕ × ℕ) ⟶ (n,n) := ⟨homOfLE (Nat.zero_le n),homOfLE (Nat.zero_le n)⟩
  some ⟨(n,n),f,f⟩

theorem covers : Cofinal visits := by
  intro p
  let n := max p.stage.1 p.stage.2
  let f : ((0,0) : ℕ × ℕ) ⟶ (n,n) := ⟨homOfLE (Nat.zero_le n),homOfLE (Nat.zero_le n)⟩
  refine ⟨n,⟨(n,n),f,f⟩,rfl,⟨homOfLE (le_max_left _ _),homOfLE (le_max_right _ _)⟩,?_,?_⟩
  all_goals
    apply Prod.ext
    · exact Subsingleton.elim (α := (0 : Nat) ⟶ n) _ _
    · exact Subsingleton.elim (α := (0 : Nat) ⟶ n) _ _

def query := joined.search (fun _ => finitary) (fun _ => tests)
  (fun _ _ _ r => assignments r.context) covers ⟨(0 : ℕ),[],identityGoal⟩

#guard !(tryQuery (fragment (1,0)) identityGoal 3)
#guard !(tryQuery (fragment (0,1)) identityGoal 3)
#guard !(query.run 3)
#guard query.run 4

#print axioms query

end Examples

#print axioms guided
#print axioms checked

end Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch
