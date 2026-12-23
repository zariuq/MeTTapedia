module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericReplay

/-!
# Ordered search on the compiled telescope

The premises of all active instances can be asked in one round.
Replies are consumed in the order of the instance list. Each instance
takes exactly its arity before the next instance is visited. A nullary
instance contributes one receipt even when the round asks no questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

namespace Search

abbrev Plan := Nat × Values × List Goal

def locals (q : Goal) : List Receipt :=
  ((List.range q.2.1.length).filter fun i => decide (q.2.1[i]? = some q.2.2)).map Receipt.hyp

def attempt (g : Gate) (rs : Table) (q : Goal) (i : Nat) (vs : Values) : Option Plan :=
  rs[i]?.bind fun r => (instantiate g q vs r).map fun qs => (i,vs,qs)

def round (g : Gate) (rs : Table) (offers : Family.Offers) (q : Goal) : List Plan :=
  (List.range rs.length).flatMap fun i =>
    (offers i).flatMap fun vs => (attempt g rs q i vs).toList

def fill (sub : Goal → List Receipt) (p : Plan) : List Receipt :=
  (p.2.2.mapM sub).map (Receipt.rule p.1 p.2.1)

def solve (g : Gate) (rs : Table) (offers : Family.Offers) : Nat → Goal → List Receipt
  | 0,_ => []
  | n+1,q => locals q ++ (round g rs offers q).flatMap (fill (solve g rs offers n))

variable (f : Family) (offers : Family.Offers)

theorem locals_eq (q : f.Question) :
    locals (goal f q) =
      ((List.range q.hyps.length).filter fun i =>
        (Family.variableAt (α := f.J) q.concl q.hyps i).isSome).map Receipt.hyp := by
  simp only [locals,goal]
  erw [List.length_map]
  apply congrArg (List.map Receipt.hyp)
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (local_iff f q.hyps q.concl i))

theorem branch {n : Nat} {sub : Goal → List Receipt}
    (ih : ∀ q, sub (goal f q) = f.search offers n q)
    (q : f.Question) (i : Nat) (vs : Values) :
    (attempt f.gate (table f) (goal f q) i vs).toList.flatMap (fill sub) =
      (f.branch (f.search offers n) q i vs).map (Receipt.rule i vs) := by
  by_cases bound : i < f.rules.length
  · have chosen : (table f)[i]? = some (schema f.headers (f.rules.get ⟨i,bound⟩)) := by
      rw [table,List.getElem?_map,List.getElem?_eq_getElem bound]
      rfl
    rw [attempt,chosen,Option.bind_some,instantiate_eq,Family.branch,dite_eq_left bound]
    cases f.activate q ⟨i,bound⟩ vs with
    | none => rfl
    | some d =>
      simp only [Option.map_some,Option.toList_some,List.flatMap_singleton,fill,List.mapM_map]
      have fn : sub ∘ goal f = f.search offers n := funext ih
      rw [fn]
  · have missing : (table f)[i]? = none := List.getElem?_eq_none (by simp [table]; omega)
    rw [attempt,missing,Family.branch,dite_eq_right bound]
    rfl

theorem solve_eq (n : Nat) (q : f.Question) :
    solve f.gate (table f) offers n (goal f q) = f.search offers n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [solve,Family.search,locals_eq,round]
    have count : (table f).length = f.rules.length := List.length_map _
    simp only [count,List.flatMap_assoc,branch f offers ih]

abbrev Replies := List (List Receipt)
abbrev State := Replies × List Receipt

def add (choices : List Receipt) (tails : Replies) : Replies :=
  choices.flatMap fun x => tails.map (x :: ·)

def product (rs : Replies) : Replies := rs.foldr add [[]]

theorem product_eq (qs : List Goal) (sub : Goal → List Receipt) :
    product (qs.map sub) = qs.mapM sub := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.mapM_cons]
    change add (sub q) (product (qs.map sub)) = _
    rw [ih]
    simp only [add,bind,pure,List.map_eq_flatMap]

def consume (s : State) (p : Plan) : State :=
  (s.1.drop p.2.2.length,
    s.2 ++ (product (s.1.take p.2.2.length)).map (Receipt.rule p.1 p.2.1))

def ask (ps : List Plan) : List Goal := ps.flatMap (·.2.2)

def collect (ps : List Plan) (rs : Replies) : List Receipt := (ps.foldl consume (rs,[])).2

theorem consume_all (sub : Goal → List Receipt) (ps : List Plan) (acc : List Receipt) :
    ps.foldl consume ((ask ps).map sub,acc) = ([],acc ++ ps.flatMap (fill sub)) := by
  induction ps generalizing acc with
  | nil => simp [ask]
  | cons p ps ih =>
    have head : ask (p :: ps) = p.2.2 ++ ask ps := List.flatMap_cons
    have length : (p.2.2.map sub).length = p.2.2.length := List.length_map _
    rw [List.foldl_cons,head,List.map_append,consume]
    have take : ((p.2.2.map sub) ++ (ask ps).map sub).take p.2.2.length = p.2.2.map sub := by
      rw [← length,List.take_left]
    have drop : ((p.2.2.map sub) ++ (ask ps).map sub).drop p.2.2.length = (ask ps).map sub := by
      rw [← length,List.drop_left]
    simp only [take,drop,product_eq,ih,List.flatMap_cons,List.append_assoc,fill]

theorem collect_eq (ps : List Plan) (sub : Goal → List Receipt) :
    collect ps ((ask ps).map sub) = ps.flatMap (fill sub) := by
  rw [collect,consume_all]
  rfl

end Search

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
