module

public import Mettapedia.Languages.Lean.Spec.NestedKeys
import Mathlib.Data.List.Forall2

/-!
# An exact execution trace for the nested-copy queue

Every nonterminal iteration names its input request, the row
loaded for it and the resulting queue after scanning that row.
Processing order is part of the trace. The counter measures
visits, independently of the size of constructor expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

variable {E : Env} {src : InductDecl} {fuel pos remaining : Nat}
    {q : Queue} {rs : List Request}

inductive Visits (E : Env) (src : InductDecl) (fuel : Nat) :
    Nat → Queue → List Request → Prop
  | stop {q : Queue} {pos : Nat} : pos = q.requests.length → Visits E src fuel pos q q.requests
  | next {q out : Queue} {pos : Nat} {rs : List Request} {r : Request} {d : Loaded} :
    q.requests[pos]? = some r →
    load E src r = .ok d →
    scan E src fuel d.row.ctors q = .ok out →
    Visits E src fuel (pos + 1) out rs →
    Visits E src fuel pos q rs

theorem Visits.bound (steps : Visits E src fuel pos q rs) : pos ≤ rs.length := by
  induction steps with
  | stop eq => exact Nat.le_of_eq eq
  | next _ _ _ _ ih => omega

theorem Visits.run (steps : Visits E src fuel pos q rs)
    (room : rs.length ≤ pos + remaining) :
    close E src fuel remaining pos q = .ok rs := by
  induction steps generalizing remaining with
  | stop eq =>
    cases remaining with
    | zero => rw [close,ite_eq_left eq]
    | succ => rw [close,List.getElem?_eq_none (by omega)]
  | next atPos row scanned tail ih =>
    cases remaining with
    | zero => have := tail.bound;omega
    | succ =>
      rw [close,atPos]
      exact bind_ok.mpr ⟨_,row,bind_ok.mpr ⟨_,scanned,ih (by omega)⟩⟩

theorem close_exact (active : pos ≤ q.requests.length) :
    close E src fuel remaining pos q = .ok rs ↔
      Visits E src fuel pos q rs ∧ rs.length ≤ pos + remaining := by
  refine ⟨?_,fun h => h.1.run h.2⟩
  intro ok
  induction remaining generalizing pos q with
  | zero =>
    rw [close] at ok
    split at ok
    · cases ok
      exact ⟨.stop (by assumption),by omega⟩
    · contradiction
  | succ k ih =>
    rw [close] at ok
    split at ok
    · rename_i missing
      have := List.getElem?_eq_none_iff.mp missing
      cases ok
      exact ⟨.stop (by omega),by omega⟩
    · rename_i found
      obtain ⟨d,row,more⟩ := bind_ok.mp ok
      obtain ⟨next,scanned,last⟩ := bind_ok.mp more
      have len := (scan_growth scanned).order.length_le
      have inside := List.getElem?_eq_some_iff.mp found
      obtain ⟨_,_⟩ := inside
      obtain ⟨visits,total⟩ := ih (by omega : pos+1 ≤ next.requests.length) last
      exact ⟨.next found row scanned visits,by omega⟩

structure Discovery (E : Env) (src : InductDecl) (fuel : Nat) (rs : List Request) : Prop where
  start : ∃ q, scan E src fuel ((src.types.map (sourceRow src)).flatMap Row.ctors) {} = .ok q ∧
    Visits E src fuel 0 q rs
  capacity : rs.length ≤ fuel

theorem gather_exact :
    gather E src fuel = .ok rs ↔ Discovery E src fuel rs := by
  rw [gather]
  constructor
  · intro ok
    obtain ⟨q,front,tail⟩ := bind_ok.mp ok
    obtain ⟨steps,capacity⟩ := (close_exact (Nat.zero_le _)).mp tail
    exact ⟨⟨q,front,steps⟩,by simpa using capacity⟩
  · rintro ⟨⟨q,front,steps⟩,capacity⟩
    exact bind_ok.mpr ⟨q,front,steps.run (by simpa using capacity)⟩

theorem expansion_capacity {ext : Bool} {safety : Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion}
    (ok : expand E fuel src ext safety eqL pg = .ok p) : p.copies.length ≤ fuel := by
  obtain ⟨_,_,trace⟩ := expand_trace ok
  rw [trace.copies,List.length_map,← trace.generated.length_eq]
  exact (gather_exact.mp trace.discovered).capacity

end Mettapedia.Languages.Lean.Spec.Nested
