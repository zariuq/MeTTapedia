module

public import Mettapedia.Languages.Lean.Spec.NestedGeneration

/-!
# Closing the ordered queue of installed specializations
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

/-- Process the whole constructor telescope in order, opening only the
common parameter prefix. Each visit can add an entire mutual group. -/
def scan (E : Env) (src : InductDecl) (fuel : Nat) :
    List Telescope → Queue → Except Error Queue
  | [], q => .ok q
  | t :: ts, q => do
    let (_, q') ← (walk E src (register E fuel) 0 t.body).run q
    scan E src fuel ts q'

/-- The installed family at the head of the queue may expose another
nested application. The work bound counts generated types, independently
of expression depth. -/
def close (E : Env) (src : InductDecl) (fuel : Nat) :
    Nat → Nat → Queue → Except Error (List Request)
  | 0, pos, q =>
    if pos = q.requests.length then .ok q.requests else .error .exhausted
  | remaining + 1, pos, q =>
    match q.requests[pos]? with
    | none => .ok q.requests
    | some request => do
      let d ← load E src request
      let q' ← scan E src fuel d.row.ctors q
      close E src fuel remaining (pos+1) q'

/-- Every declared row precedes every newly generated row. -/
def gather (E : Env) (src : InductDecl) (fuel : Nat) : Except Error (List Request) := do
  let q ← scan E src fuel ((src.types.map (sourceRow src)).flatMap Row.ctors) {}
  close E src fuel fuel 0 q

variable {E : Env} {src : InductDecl} {fuel : Nat} {rs : List Request}

/-- If replacement introduced no temporary names into these constructor
telescopes, scanning them does not add a single request. -/
theorem scan_inert {ts : List Telescope} (q : Queue)
    (noneUsed : ∀ t ∈ ts, ∃ e, walk E src (resolve rs) 0 t.body = .ok e ∧
      e.mentions (rs.map Request.temporary) = false) :
    scan E src fuel ts q = .ok q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨e, he, free⟩ := noneUsed t (List.mem_cons_self ..)
    rw [scan, walk_inert (register E fuel) he free, StateT.run_pure]
    exact ih fun t ht => noneUsed t (List.mem_cons_of_mem _ ht)

theorem gather_inert
    (noneUsed : ∀ t ∈ src.types, ∀ c ∈ (sourceRow src t).ctors,
      ∃ e, walk E src (resolve rs) 0 c.body = .ok e ∧
        e.mentions (rs.map Request.temporary) = false) :
    gather E src fuel = .ok [] := by
  unfold gather
  have unchanged := scan_inert (E := E) (src := src) (rs := rs) (fuel := fuel)
      (ts := (src.types.map (sourceRow src)).flatMap Row.ctors) {} (by
        intro c hc
        obtain ⟨row, member, used⟩ := List.mem_flatMap.mp hc
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp member
        exact noneUsed t ht c used)
  rw [unchanged]
  cases fuel <;> rfl

/-- Advancing the queue requires reading and scanning the row at this
exact ordinal. Empty groups and unreferenced mutual siblings are kept. -/
theorem close_step {q : Queue} {remaining pos : Nat} {r : Request}
    (entry : q.requests[pos]? = some r)
    (h : close E src fuel (remaining+1) pos q = .ok rs) :
    ∃ (d : Loaded) (q' : Queue), Installed E src d.copy d.row ∧ d.copy.container = r.container ∧
      d.row.name = r.temporary ∧ scan E src fuel d.row.ctors q = .ok q' ∧
      close E src fuel remaining (pos+1) q' = .ok rs := by
  rw [close, entry] at h
  obtain ⟨d, loaded, h⟩ := bind_ok.mp h
  obtain ⟨q', scanned, rest⟩ := bind_ok.mp h
  obtain ⟨hc, ht, valid⟩ := load_sound loaded
  exact ⟨d, q', valid, hc, ht, scanned, rest⟩

end Mettapedia.Languages.Lean.Spec.Nested
