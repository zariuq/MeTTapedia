module

public import Mettapedia.Languages.MeTTa.HE.LiteralListFold

/-!
# Reversal by append under HE

Reversal by repeated append is already expensive. Re-entering the
evaluator on each freshly produced suffix adds a cubic number of
fields to the evaluator's inputs. A trusted literal list avoids that
additional work. The original repeated appends are still present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.LiteralList

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open TupleProjection (tuple)

variable {xs : List GroundedValue}
  (s : Space) (d : GroundedDispatch) (live : List Atom) (fuel : ℕ) (reuse : Bool)

def reverse : ℕ → Atom → Bindings → Answers
  | 0,_,_ => []
  | _+1,.expression [],b =>
    deliver s d live fuel reuse (.expression []) b fun a t n => [(a,t,n)]
  | depth+1,left,b =>
    split s d live fuel reuse left b fun a rest t i =>
      (reverse depth rest t).flatMap fun (back,u,j) =>
        put s d live fuel reuse a (.expression []) u fun last v k =>
          (append s d live fuel reuse depth back last v).map fun (answer,w,h) =>
            (answer,w,i+j+k+h)

def reentries : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+n + reentries n + 1 + (n+1)*(n+1)

theorem reentries_exact (n : ℕ) : 3 * reentries n = n^3 + 3*n^2 + 5*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reentries]
    calc
      _ = 3 * reentries n + 3 * (n^2 + 3*n + 3) := by ring
      _ = _ := by rw [ih]; ring

theorem reverse_exact (named : Named s) (ok : Literals d xs)
    (b : Bindings) {depth : ℕ} (limit : xs.length < depth)
    (enough : xs.length + 4 ≤ fuel) :
    reverse s d live fuel reuse depth (tuple xs) b =
      [(tuple xs.reverse,b,price reuse (reentries xs.length))] := by
  induction xs generalizing depth with
  | nil =>
    cases depth with
    | zero => omega
    | succ depth =>
      change reverse _ _ _ _ _ _ (.expression []) _ = _
      rw [reverse]
      exact deliver_list s d live fuel reuse named ok b enough (fun a t n => [(a,t,n)])
  | cons x xs ih =>
    cases depth with
    | zero => omega
    | succ depth =>
      rw [List.length_cons] at limit enough
      have tail := ih ok.parts.2 (depth := depth) (by omega) (by omega)
      have unit : Literals d [x] := Literals.cons ok.parts.1 (by simp [Literals])
      have step : reverse s d live fuel reuse (depth+1) (tuple (x::xs)) b =
          split s d live fuel reuse (tuple (x::xs)) b fun a rest t i =>
            (reverse s d live fuel reuse depth rest t).flatMap fun (back,u,j) =>
              put s d live fuel reuse a (tuple []) u fun last v k =>
                (append s d live fuel reuse depth back last v).map fun (answer,w,h) =>
                  (answer,w,i+j+k+h) := by
        simp only [tuple,List.map_cons,List.map_nil]
        rw [reverse]
        simp
      rw [step, split_list s d live fuel reuse named ok b (by omega)]
      simp only [tail, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [put_list s d live fuel reuse named unit b (by simp; omega)]
      rw [append_exact s d live fuel reuse named ok.parts.2.reverse unit b
          (depth := depth) (by simp; omega) (by simp; omega)]
      cases reuse <;> simp [price,reentries]

/-- At every length the two runs agree as ordered observations,
including the bindings passed to the caller. -/
theorem reuse_safe (named : Named s) (ok : Literals d xs)
    (b : Bindings) {depth : ℕ} (limit : xs.length < depth)
    (enough : xs.length + 4 ≤ fuel) :
    (reverse s d live fuel true depth (tuple xs) b).map (fun r => (r.1,r.2.1)) =
      (reverse s d live fuel false depth (tuple xs) b).map (fun r => (r.1,r.2.1)) := by
  rw [reverse_exact _ _ _ _ _ named ok b limit enough, reverse_exact _ _ _ _ _ named ok b limit enough]
  rfl

end Mettapedia.Languages.MeTTa.HE.LiteralList
