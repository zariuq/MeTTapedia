module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTermCodes

/-!
# A numerical view of the selected telescope

Resolve declaration occurrences and bind names in the syntax of
each individual premise. The depth at which an assumption was
introduced is retained separately from the depth of its use.
Weakening acts on its native terms before appending the caller's
hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment (weakenHyps)
open FormationLaws.Patterns (ren ren_comp ren_id)
open Family (assign)

abbrev Fact := Nat × List Pattern
abbrev Goal := Nat × List Fact × Fact
abbrev Invocation := Option Fact
abbrev Assumption := Nat × Invocation
abbrev Slot := Nat × List Assumption × Invocation
abbrev Test := Claim × Nat × Paths.State × Paths.State
abbrev Schema := List String × Invocation × List Slot × List Test

def shift (k : Nat) (j : Fact) : Fact := (j.1,j.2.map (ren (· + k)))

theorem shift_zero (j : Fact) : shift 0 j = j := by
  simp [shift,show ren (fun i => i) = id from funext ren_id]

theorem shift_add (i j : Nat) (x : Fact) : shift j (shift i x) = shift (i+j) x := by
  simp only [shift,List.map_map]
  apply congrArg (Prod.mk x.1)
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,← ren_comp,Nat.add_assoc]

def bound (scope : List String) : Pattern → Pattern :=
  CoreReduction.bindNames (scope.map some)

def call (ds : List Declaration) (scope : List String) (c : Call) : Invocation := do
  let i ← declIndex ds c.head
  guard ((places (ds.get i)).length = c.args.length)
  return (i.val,c.args.map (bound scope))

def slot (ds : List Declaration) (p : Leaf) : Slot :=
  (p.scope.length,
   p.facts.map (fun h => (h.1.length,call ds (names h.1) h.2)),
   call ds (names p.scope) p.call)

def test (c : Condition) : Test :=
  (c.claim,c.scope.length,(c.input,bound (names c.scope) c.left),
    (c.output,bound (names c.scope) c.right))

def schema (ds : List Declaration) (r : Judgments.Inference) : Schema :=
  (r.context.map Prod.fst,call ds [] r.conclusion,(slots r).map (slot ds),
    (conditionsList [] r.premises).map test)

def invoke (vs : Values) (k : Nat) (target : Invocation) : Option Fact := do
  let (i,ps) ← target
  return (i,← ps.mapM (read (k,vs)))

def assume (vs : Values) (depth : Nat) (a : Assumption) : Option Fact :=
  (invoke vs a.1 a.2).map (shift (depth-a.1))

def premise (q : Goal) (vs : Values) (p : Slot) : Option Goal := do
  let facts ← p.2.1.mapM (assume vs p.1)
  return (q.1 + p.1,facts ++ q.2.1.map (shift p.1),← invoke vs p.1 p.2.2)

def permit (g : Gate) (vs : Values) (c : Test) : Bool :=
  match read (c.2.1,vs) c.2.2.1.2,read (c.2.1,vs) c.2.2.2.2 with
  | some x,some y => g.check c.1 c.2.2.1.1 c.2.2.2.1 x y c.2.1
  | _,_ => false

variable (f : Family)

def fact (j : f.J) : Fact := (j.1.val,j.2)
def goal (q : f.system.Judgment) : Goal := (q.vars,q.hyps.map (fact f),fact f q.concl)

theorem fact_injective : Function.Injective (fact f) := by
  rintro ⟨i,xs⟩ ⟨j,ys⟩ h
  obtain ⟨hi,hp⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext hi) hp

theorem read_args (vs : Values) (scope : List String) (ts : List TypeExpr) (ps : List Pattern) :
    readArgs f.object scope (assign vs) ts ps =
      if ts.length = ps.length then (ps.map (bound scope)).mapM (read (scope.length,vs))
      else none := by
  induction ts generalizing ps with
  | nil => cases ps <;> rfl
  | cons t ts ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [readArgs,ih,List.map_cons,List.mapM_cons]
      by_cases len : ts.length = ps.length
      · simp only [len,List.length_cons,↓reduceIte]
        cases (ps.map (bound scope)).mapM (read (scope.length,vs)) <;> rfl
      · simp [len]
        cases f.object.read t scope (assign vs) p <;> rfl

theorem read_call (vs : Values) (scope : List String) (c : Call) :
    invoke vs scope.length (call f.headers scope c) =
      (readCall f.object f.headers scope (assign vs) c).map (fact f) := by
  cases h : declIndex f.headers c.head with
  | none => simp only [call,invoke,readCall,h]; rfl
  | some i =>
    by_cases len : (places f.headers[i.val]).length = c.args.length <;>
      simp only [call,invoke,readCall,h,Option.bind_some,bind,pure,guard,List.get_eq_getElem,
        read_args, show f.headers[i] = f.headers[i.val] from rfl,len,↓reduceIte]
    · cases (c.args.map (bound scope)).mapM (read (scope.length,vs)) <;> rfl
    · rfl

theorem action (n : Nat) (j : f.J) :
    shift n (fact f j) = fact f (actJ f.object f.headers (· + n) j) := rfl

theorem read_facts (vs : Values) (k : Nat) (hs : List (List (String × TypeExpr) × Call)) :
    (hs.map fun h => (h.1.length,call f.headers (names h.1) h.2)).mapM (assume vs k) =
      (readFacts f.object f.headers k (assign vs) hs).map (List.map (fact f)) := by
  induction hs with
  | nil => rfl
  | cons head hs ih =>
    obtain ⟨s,c⟩ := head
    have length : s.length = (names s).length := by simp [names]
    simp only [List.map_cons,List.mapM_cons,ih,readFacts,assume]
    conv_lhs =>
      arg 1
      arg 2
      rw [length,read_call f]
    cases readCall f.object f.headers (names s) (assign vs) c <;>
      cases readFacts f.object f.headers k (assign vs) hs <;> rfl

theorem depth (n : Nat) (bs : List TypeExpr) :
    contexts.extAll n bs = n + bs.length := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change contexts.extAll (n+1) bs = _
    erw [ih,List.length_cons]
    change n+1+bs.length = n+(bs.length+1)
    omega

theorem weakened (n : Nat) (bs : List TypeExpr) (hs : List f.J) :
    (weakenHyps (Γ := n) (Jd := judgments f.object f.headers) weakening.wk bs hs).map (fact f) =
      (hs.map (fact f)).map (shift bs.length) := by
  induction bs generalizing n hs with
  | nil => simp [show shift 0 = id from funext shift_zero,weakenHyps]
  | cons b bs ih =>
    change (weakenHyps (Γ := n+1) (Jd := judgments f.object f.headers) weakening.wk bs
      (hs.map (actJ f.object f.headers (· + 1)))).map (fact f) = _
    erw [ih]
    change ((hs.map (fun x : f.J => show f.J from actJ f.object f.headers (· + 1) x)).map
      (fact f)).map (shift bs.length) = _
    simp only [List.map_map,List.length_cons]
    erw [List.map_map]
    apply List.map_congr_left
    intro x _
    exact (congrArg (shift bs.length) (action f 1 x).symm).trans <|
      (shift_add 1 bs.length (fact f x)).trans (by rw [Nat.add_comm 1]; rfl)

theorem condition (vs : Values) (c : Condition) :
    permit f.gate vs (test c) = f.permitted (assign vs) c := by
  unfold permit test Family.permitted
  have length : c.scope.length = (names c.scope).length := by simp [names]
  rw [length]
  dsimp only [Family.object, FormationLaws.Patterns.model,FormationLaws.Patterns.read,read,bound]
  cases FormationLaws.Patterns.term (names c.scope).length (assign vs)
      (CoreReduction.bindNames ((names c.scope).map some) c.left) <;>
    cases FormationLaws.Patterns.term (names c.scope).length (assign vs)
      (CoreReduction.bindNames ((names c.scope).map some) c.right) <;> rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
