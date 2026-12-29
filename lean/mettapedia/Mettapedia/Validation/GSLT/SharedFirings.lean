module

public import Mettapedia.Validation.GSLT.SharedFields
public import Mettapedia.Validation.GSLT.ReceiptAssignment

/-!
# Replay of shared closed rule instances

This path checks the same dependent schemes as the general receipt
reader. A row reuses previously derived children at precisely their
endpoints, in the order and with the multiplicities of the rule.
The list of available objects is only a source of typing derivations.
It cannot supply a missing proof of a premise.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SharedFirings

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments Motion
open SharedFields (sameTerm)

variable (T : Theory)

structure Pair where
  lhs : Endpoint 0
  rhs : Endpoint 0

def claim (p : Pair) : Query T := ⟨0,.nil,[],.step p.lhs p.rhs⟩

def same (a b : Endpoint 0) : Option (PLift (a = b)) := do
  let .isTrue h := sameTerm a.type b.type | none
  let .isTrue k := sameTerm a.value b.value | none
  return ⟨by cases a; cases b; cases h; cases k; rfl⟩

def exactStep {ds : Signature} (p : Pair) : (q : Sequent ds) →
    Option (PLift (q = ⟨0,.nil,[],.step p.lhs p.rhs⟩))
  | ⟨0,.nil,[],.step a b⟩ => do
    let l ← same a p.lhs
    let r ← same b p.rhs
    return ⟨by rw [l.down,r.down]⟩
  | _ => none

structure Row where
  pair : Pair
  derived : Derives T (claim T pair)

def aligned : (xs : List (Query T)) → (ys : List (Row T)) →
    Option (PLift (xs = ys.map (fun p => claim T p.pair)))
  | [],[] => some ⟨rfl⟩
  | x :: xs,y :: ys => do
    let h ← exactStep y.pair x
    let t ← aligned xs ys
    return ⟨congrArg₂ List.cons h.down t.down⟩
  | _,_ => none

/-- Only traverse syntax from the declaration. Assigning a variable
retains a reference to the entire object at that slot. -/
def slotsAt {n : Nat} : Term n → Term 0 → ReceiptAssignment.Clues 0
  | .var i,x => [(i.val,x)]
  | .app f x,.app g y => slotsAt f g ++ slotsAt x y
  | _,_ => []

def clues {n : Nat} {ds : Signature} : Goal ds n → Pair → ReceiptAssignment.Clues 0
  | .step a b,p =>
    slotsAt a.value p.lhs.value ++ slotsAt b.value p.rhs.value ++
    slotsAt a.type p.lhs.type ++ slotsAt b.type p.rhs.type
  | _,_ => []

def proposed (i : T.Index) (p : Pair) (parents : List (Row T)) :
    Option (Assignment (T.atIndex i).size 0) := do
  let r := T.atIndex i
  let localCalls := (r.premises ids r.telescope []).children
  let hints := clues r.conclusion p ++
    (localCalls.zip parents).flatMap (fun (x,u) => clues x.goal u.pair)
  let xs ← ReceiptAssignment.assignment r.size hints
  vector r.size xs

theorem fired (i : T.Index) (p : Pair) (ps : List (Row T))
    (σ : Assignment (T.atIndex i).size 0)
    (out : (applyAt (T.atIndex i) .nil [] σ).result = claim T p)
    (formed : Valid T.entry (applyAt (T.atIndex i) .nil [] σ).obligations.checks)
    (children : (applyAt (T.atIndex i) .nil [] σ).obligations.children =
      ps.map (fun x => claim T x.pair))
    (ready : (applyAt (T.atIndex i) .nil [] σ).obligations.waiting = []) :
    Derives T (claim T p) := by
  apply (unfold_at T _).mpr
  change Changes T (Derives T) ⟨0,.nil,[],p.lhs⟩ ⟨0,.nil,[],p.rhs⟩
  refine ⟨_,_,.refl _,⟨claim T p,rfl,?_⟩,.refl _⟩
  refine ⟨i,0,.nil,[],σ,out.symm,ready,formed,?_⟩
  intro q hq
  rw [children] at hq
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
  exact r.derived

def check (cache : SharedFields.Known T.entry) (i : T.Index) (p : Pair)
    (ps : List (Row T)) : Option (Row T) := do
  let σ ← proposed T i p ps
  let f := applyAt (T.atIndex i) .nil [] σ
  let out ← exactStep p f.result
  let children ← aligned T f.obligations.children ps
  let typed ← SharedFields.validate T.entry (allowance T.entry) cache f.obligations.checks
  if ready : f.obligations.waiting.isEmpty then
    return ⟨p,fired T i p ps σ out.down typed.down children.down (List.isEmpty_iff.mp ready)⟩
  else none

variable (P : IndCompiler.Contextual.Program)

def checkedClaim (row : Row P.root) : P.Claim :=
  ⟨claim P.root row.pair,step_typed P.root (q := claim P.root row.pair) (x := ⟨0,.nil,[],row.pair.lhs⟩)
    (y := ⟨0,.nil,[],row.pair.rhs⟩) rfl row.derived⟩

theorem replay (row : Row P.root) :
    P.system.Derives (· ∈ ([] : List P.Claim)) (checkedClaim P row) := by
  apply (P.derives_iff ..).mpr
  intro D _ close _
  exact (typed_iff P.root _).mpr ⟨(checkedClaim P row).property,row.derived⟩ D close

universe u

theorem executes (row : Row P.root)
    {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    (∃ i lines, P.code.issue ([],checkedClaim P row) i = some lines) ∧
    RuleExecution.proves P.system X a prior [] (checkedClaim P row) := by
  have h := replay P row
  obtain ⟨w,ok⟩ := (RuleExecution.accepts_iff _ _ P.presents [] _).mpr h
  obtain ⟨i,seen⟩ := (P.code.issued ([],checkedClaim P row) w).mpr ok
  exact ⟨⟨i,w,seen⟩,(RuleExecution.proves_iff ..).mpr h⟩

#print axioms fired
#print axioms executes

end Mettapedia.Validation.GSLT.SharedFirings
