module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Reads
public import Mathlib.Basic.Nontrivial.Defs

/-!
# Work that a growing function requires

Count requests for a newly compiled artifact and probes of an
independently addressable posting. The cost of the posting directory,
physical removal within a posting and running each selected body are
separate. If artifacts are already shared or a caller has stronger
static information, the probe model changes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Price

open Mettapedia.GSLT.Memo
open Mettapedia.Machines.ReadOnlyQuery (Program run run_eq_of_agrees run_agrees)

variable {K P R : Type*}

def gather : Book R → Book P → Calls (Row R) P (Book P)
  | [], seen => .pure seen.reverse
  | r :: rs, seen => .call r fun p => gather rs ((r.1,p)::seen)

def rebuild (rs : Book R) : Calls (Row R) P (Book P) := gather rs []

theorem visits (rs : Book R) (service : Row R → P) (seen : Book P) :
    (gather rs seen).trace service = rs ∧
    (gather rs seen).run service = seen.reverse ++ rs.map (fun r => (r.1,service r)) := by
  induction rs generalizing seen with
  | nil => simp [gather,Calls.run,Calls.trace]
  | cons r rs ih =>
    obtain ⟨visit,answers⟩ := ih ((r.1,service r)::seen)
    simp [gather,Calls.trace,Calls.run,visit,answers]

theorem asks_all (rs : Book R) (service : Row R → P) :
    (rebuild rs).trace service = rs :=
  (visits rs service []).1

def rebuildWork (service : Row R → P) : Book R → Book R → Nat
  | _, [] => 0
  | db, e::rest => ((rebuild (e::db)).trace service).length + rebuildWork service (e::db) rest

theorem repeated (service : Row R → P) (db extra : Book R) :
    2 * rebuildWork service db extra =
      extra.length * (2 * db.length + extra.length + 1) := by
  induction extra generalizing db with
  | nil => simp [rebuildWork]
  | cons e rest ih =>
    rw [rebuildWork,asks_all,Nat.mul_add,ih]
    simp only [List.length_cons]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
    omega

variable [DecidableEq K]

theorem incremental (key : R → Option K) (service : Row R → P)
    (db : Index K P) (extra : Book R) :
    (update key (extra.map Edit.put) db).trace service = extra := by
  rw [requested]
  induction extra with
  | nil => rfl
  | cons e rest ih => rw [List.map_cons,requests,ih]

/-- With no prior knowledge of the new artifact, an algorithm that
produces the exact index must ask for that artifact. -/
theorem one_required [Nontrivial P] (key : R → Option K) (db : Index K P) (e : Row R)
    (p : Calls (Row R) P (Index K P))
    (ok : ∀ service, p.run service = insert key (fun _ => service e) e db)
    (service : Row R → P) : e ∈ p.trace service := by
  classical
  by_contra absent
  obtain ⟨alt,diff⟩ := exists_ne (service e)
  let changed := Function.update service e alt
  have eq : p.run changed = p.run service :=
    p.run_congr fun j hj => Function.update_of_ne (by rintro rfl; exact absent hj) _ _
  rw [ok,ok] at eq
  have same := congrFun eq (key e.2)
  simp [changed,insert,prepare] at same
  exact diff same

/-- Each of the two postings, including an empty one, can change the
length of the answer all by itself. -/
theorem both_required [Nonempty P] (q : K) (p : Reads.Query K P (Book P))
    (ok : ∀ db, (run db p).answer = candidates db q) (db : Index K P)
    (loc : Option K) (member : loc = none ∨ loc = some q) :
    loc ∈ (run db p).reads.map Prod.fst := by
  by_contra miss
  obtain ⟨payload⟩ := ‹Nonempty P›
  let next := Function.update db loc ((0,payload)::db loc)
  have again : run next p = run db p := by
    apply run_eq_of_agrees
    intro entry hit
    have away : entry.1 ≠ loc := by
      intro same
      exact miss (List.mem_map.mpr ⟨entry,hit,same⟩)
    exact (Function.update_of_ne away _ _).trans (run_agrees db p entry hit)
  have different := congrArg (fun o => o.answer.length) again
  simp only [ok,size] at different
  rcases member with rfl|rfl <;> simp [next] at different

theorem minimum [Nonempty P] (q : K) (p : Reads.Query K P (Book P))
    (ok : ∀ db, (run db p).answer = candidates db q) (db : Index K P) :
    (run db (Reads.lookup q)).reads.length ≤ (run db p).reads.length := by
  have a := both_required q p ok db none (.inl rfl)
  have b := both_required q p ok db (some q) (.inr rfl)
  rw [(Reads.lookup_result db q).2]
  generalize h : (run db p).reads = rs at *
  match rs with
  | [] => simp at a
  | [_] =>
    simp at a b
    have impossible := a.trans b.symm
    contradiction
  | _::_::_ => simp

end Price

end Mettapedia.GSLT.Compilation.BottomUp.Growing
