module

public import Mettapedia.Languages.MeTTa.HE.LiteralList

/-!
# Returning a list through a recursive consumer

Compare the same left-to-right recursion with or without re-entering HE
on each split field and constructed list. The result contains the
answer, its bindings, and a count of the fields presented for re-entry.
Projection and construction still use the HE primitives in both cases.
The count excludes the physical work of a split or a construction.

The depth allowance bounds invocations of this recursive consumer.
The evaluator allowance is local to each HE call, as in
`TupleProjection.destructure_resume`. Neither is machine time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.LiteralList

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open TupleProjection (tuple)

variable {s : Space} {d : GroundedDispatch} {x : GroundedValue}
  {xs ys : List GroundedValue} {A : Type}

def fields : Atom → ℕ
  | .expression entries => entries.length
  | _ => 1

def price (reuse : Bool) (n : ℕ) := if reuse then 0 else n

variable (s : Space) (d : GroundedDispatch) (live : List Atom) (fuel : ℕ) (reuse : Bool)

def deliver (x : Atom) (b : Bindings) (k : Atom → Bindings → ℕ → List A) : List A :=
  if reuse then k x b 0
  else (evalAtom s d x Atom.undefinedType b fuel live).flatMap fun entry =>
    k entry.1 entry.2 (fields x)

def split (xs : Atom) (b : Bindings) (k : Atom → Atom → Bindings → ℕ → List A) : List A :=
  (minimalStep s d (.expression [.symbol "decons-atom",xs]) b (fuel+1) live).flatMap
    fun entry => match entry with
    | (.expression [a,t],env) =>
      deliver s d live fuel reuse a env fun hd b₁ h =>
      deliver s d live fuel reuse t b₁ fun tl b₂ r =>
      k hd tl b₂ (h+r)
    | _ => []

def put (x xs : Atom) (b : Bindings) (k : Atom → Bindings → ℕ → List A) : List A :=
  (minimalStep s d (.expression [.symbol "cons-atom",x,xs]) b (fuel+1) live).flatMap
    fun entry => deliver s d live fuel reuse entry.1 entry.2 k

theorem deliver_list (named : Named s) (ok : Literals d xs) (b : Bindings)
    (enough : xs.length+4 ≤ fuel) (k : Atom → Bindings → ℕ → List A) :
    deliver s d live fuel reuse (tuple xs) b k = k (tuple xs) b (price reuse xs.length) := by
  have count : fields (tuple xs) = xs.length := by simp [fields,tuple]
  cases reuse <;> simp [deliver,own named ok b live fuel enough,count,price]

theorem split_list (named : Named s) (ok : Literals d (x :: xs)) (b : Bindings)
    (enough : xs.length+4 ≤ fuel) (k : Atom → Atom → Bindings → ℕ → List A) :
    split s d live fuel reuse (tuple (x :: xs)) b k =
      k (.grounded x) (tuple xs) b (price reuse (1+xs.length)) := by
  have projected : minimalStep s d (.expression [.symbol "decons-atom",tuple (x :: xs)]) b
      (fuel+1) live = [(.expression [.grounded x,tuple xs],b)] := by
    simp only [tuple, List.map_cons]
    rw [minimalStep]
  have first := TupleProjection.literal s d b x live (fuel := fuel) (by omega)
  simp only [split, projected, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have count : fields (tuple xs) = xs.length := by simp [fields,tuple]
  have one : fields (.grounded x) = 1 := rfl
  cases reuse <;> simp [deliver,first,own named ok.parts.2 b live fuel enough,count,price,one]

theorem put_list (named : Named s) (ok : Literals d (x :: xs)) (b : Bindings)
    (enough : xs.length+5 ≤ fuel) (k : Atom → Bindings → ℕ → List A) :
    put s d live fuel reuse (.grounded x) (tuple xs) b k =
      k (tuple (x :: xs)) b (price reuse (xs.length+1)) := by
  have made : minimalStep s d (.expression [.symbol "cons-atom",.grounded x,tuple xs]) b
      (fuel+1) live = [(tuple (x :: xs),b)] := by
    simp only [tuple,List.map_cons]
    rw [minimalStep]
  simp only [put,made,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact deliver_list s d live fuel reuse named ok b enough k

abbrev Answers := List (Atom × Bindings × ℕ)

/-- The consumer recurses on the actual tail returned by the
primitive and puts back the actual head into the recursive result. -/
def append : ℕ → Atom → Atom → Bindings → Answers
  | 0,_,_,_ => []
  | _+1,.expression [],right,b =>
    deliver s d live fuel reuse right b fun a t n => [(a,t,n)]
  | depth+1,left,right,b =>
    split s d live fuel reuse left b fun a rest t i =>
      (append depth rest right t).flatMap fun (more,u,j) =>
        put s d live fuel reuse a more u fun answer v k => [(answer,v,i+j+k)]

/-- Re-reading all the suffixes has a quadratic cost even when the
right list is empty. The proof also covers any initial bindings. -/
theorem append_exact (named : Named s) (left : Literals d xs) (right : Literals d ys)
    (b : Bindings) {depth : ℕ} (limit : xs.length < depth)
    (enough : xs.length + ys.length + 4 ≤ fuel) :
    append s d live fuel reuse depth (tuple xs) (tuple ys) b =
      [(tuple (xs ++ ys),b,price reuse ((xs.length+1)*(xs.length+ys.length)))] := by
  induction xs generalizing depth with
  | nil =>
    cases depth with
    | zero => omega
    | succ depth =>
      simp only [List.length_nil, Nat.zero_add] at enough
      change append _ _ _ _ _ _ (.expression []) _ _ = _
      rw [append,deliver_list s d live fuel reuse named right b enough]
      simp
  | cons x xs ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      rw [List.length_cons] at limit enough
      have tail := ih left.parts.2 (depth := depth) (by omega) (by omega)
      have made := Literals.cons left.parts.1 (left.parts.2.append right)
      have step : append s d live fuel reuse (depth+1) (tuple (x::xs)) (tuple ys) b =
          split s d live fuel reuse (tuple (x::xs)) b fun a rest t i =>
            (append s d live fuel reuse depth rest (tuple ys) t).flatMap fun (more,u,j) =>
              put s d live fuel reuse a more u fun answer v k => [(answer,v,i+j+k)] := by
        simp only [tuple,List.map_cons]
        rw [append]
        simp
      rw [step,split_list s d live fuel reuse named left b (by omega)]
      simp only [tail,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [put_list s d live fuel reuse named made b (by rw [List.length_append];omega)]
      cases reuse <;> simp [price]
      ring

end Mettapedia.Languages.MeTTa.HE.LiteralList
