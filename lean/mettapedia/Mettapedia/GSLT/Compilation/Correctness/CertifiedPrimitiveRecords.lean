module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptRanks

/-!
# Complete proof records

Each primitive occurrence selects its own proof. Selection is a
cartesian product in visit order. The direct checker replays just
the requested tuple of choices, including their raw offer positions.
Erasure to the inference receipt is surjective on checked proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Paths (Mode)

local instance : DecidableEq Numeric.Test := inferInstance

abbrev Item (m : Mode) := Request × Choice m

structure Record (m : Mode) where
  receipt : Receipt
  trace : List (Item m)
  deriving DecidableEq

namespace Catalog

variable (a : Catalog)

def menu (r : Request) : List (Item a.mode) :=
  (a.choices r.2.2.2).map fun c => (r,c)

def traces (p : Receipt) : List (List (Item a.mode)) :=
  (requests (Numeric.table a.family) p).toList.flatMap (List.mapM a.menu)

def audit (p : Receipt) (xs : List (Item a.mode)) : Bool :=
  decide (requests (Numeric.table a.family) p = some (xs.map Prod.fst)) &&
    xs.all fun x => a.check x.1.2.2.2 x.2

def replay (q : a.family.Question) (p : Record a.mode) :=
  if a.audit p.receipt p.trace then a.family.replay q p.receipt else none

def issue (p : Record a.mode) :=
  if a.audit p.receipt p.trace then a.family.check p.receipt else none

def expand (p : Receipt) : List (Record a.mode) :=
  if (a.family.check p).isSome then (a.traces p).map (Record.mk p) else []

private theorem combinations (rs : List Request) (xs : List (Item a.mode)) :
    xs ∈ rs.mapM a.menu ↔
      rs = xs.map Prod.fst ∧ ∀ x ∈ xs, a.check x.1.2.2.2 x.2 := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp
  | cons r rs ih =>
    cases xs with
    | nil => simp [List.mapM_cons]
    | cons x xs =>
      obtain ⟨r',c⟩ := x
      simp only [List.mapM_cons,bind,pure,List.mem_flatMap,List.mem_singleton,
        List.cons.injEq,List.map_cons,List.forall_mem_cons]
      constructor
      · rintro ⟨_,mem,_,more,rfl,rfl⟩
        obtain ⟨c,chosen,same⟩ := List.mem_map.mp mem
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        obtain ⟨eq,ok⟩ := (ih _).mp more
        exact ⟨⟨rfl,eq⟩,(a.choices_iff ..).mp chosen,ok⟩
      · rintro ⟨⟨rfl,eq⟩,ok,rest⟩
        exact ⟨(r,c),List.mem_map.mpr ⟨c,(a.choices_iff ..).mpr ok,rfl⟩,
          xs,(ih _).mpr ⟨eq,rest⟩,rfl,rfl⟩

theorem traces_iff (p : Receipt) (xs : List (Item a.mode)) :
    xs ∈ a.traces p ↔ a.audit p xs := by
  unfold traces audit
  cases requests (Numeric.table a.family) p <;>
    simp only [Option.toList_none,Option.toList_some,List.flatMap_nil,List.flatMap_singleton,
      combinations,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Option.some.injEq]
  simp

theorem audit_iff (p : Receipt) (xs : List (Item a.mode)) :
    a.audit p xs ↔ requests (Numeric.table a.family) p = some (xs.map Prod.fst) ∧
      ∀ x ∈ xs, a.check x.1.2.2.2 x.2 := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem complete {q : a.family.Question} {p : Receipt} (h : (a.family.replay q p).isSome) :
    ∃ xs, a.audit p xs := by
  obtain ⟨rs,read,ok⟩ := all_sites a.family h
  suffices ∃ xs : List (Item a.mode), rs = xs.map Prod.fst ∧ ∀ x ∈ xs, a.check x.1.2.2.2 x.2 by
    obtain ⟨xs,rfl,good⟩ := this
    exact ⟨xs,(a.audit_iff ..).mpr ⟨read,good⟩⟩
  clear read
  induction rs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨c,mem⟩ := (a.available _).mpr (ok r List.mem_cons_self)
    obtain ⟨xs,rfl,good⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    exact ⟨(r,c) :: xs,rfl,List.forall_mem_cons.mpr ⟨(a.choices_iff ..).mp mem,good⟩⟩

theorem replay_iff (q : a.family.Question) (p : Receipt) (d : a.family.Evidence q) :
    a.family.replay q p = some d ↔ ∃ xs, a.replay q ⟨p,xs⟩ = some d := by
  constructor
  · intro read
    obtain ⟨xs,ok⟩ := a.complete (Option.isSome_of_eq_some read)
    exact ⟨xs,by simp only [replay,ok,↓reduceIte,read]⟩
  · rintro ⟨xs,read⟩
    unfold replay at read
    split at read
    · exact read
    · contradiction

theorem issue_iff (p : Record a.mode) (b : Answer) :
    a.issue p = some b ↔ a.audit p.receipt p.trace ∧ a.family.check p.receipt = some b := by
  unfold issue
  split <;> simp_all

theorem issued (p : Receipt) (b : Answer) :
    a.family.check p = some b ↔ ∃ xs, a.issue ⟨p,xs⟩ = some b := by
  constructor
  · intro read
    obtain ⟨_,_,_,seen,_⟩ := (a.family.check_iff ..).mp read
    obtain ⟨xs,ok⟩ := a.complete (Option.isSome_of_eq_some seen)
    exact ⟨xs,(a.issue_iff ..).mpr ⟨ok,read⟩⟩
  · rintro ⟨xs,read⟩
    exact ((a.issue_iff ..).mp read).2

theorem expand_iff (p : Receipt) (r : Record a.mode) :
    r ∈ a.expand p ↔ r.receipt = p ∧ (a.issue r).isSome := by
  obtain ⟨q,xs⟩ := r
  simp only [expand,issue]
  by_cases same : q = p
  · subst q
    cases a.family.check p <;> cases ok : a.audit p xs <;>
      simp [ok,traces_iff]
  · simp [same,Ne.symm same]

theorem no_loss (p : Receipt) :
    (∃ r, r ∈ a.expand p) ↔ (a.family.check p).isSome := by
  constructor
  · rintro ⟨r,mem⟩
    obtain ⟨rfl,hit⟩ := (a.expand_iff ..).mp mem
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_of_eq_some ((a.issue_iff ..).mp read).2
  · intro ok
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨xs,verified⟩ := (a.issued ..).mp read
    exact ⟨⟨p,xs⟩,(a.expand_iff ..).mpr ⟨rfl,Option.isSome_of_eq_some verified⟩⟩

theorem at_choice {p : Record a.mode} {b : Answer} (h : a.issue p = some b)
    {r : Request} {c : Choice a.mode} (seen : (r,c) ∈ p.trace) :
    let t := r.2.2.2
    a.check t c ∧
      a.family.object.claim t.1 t.2.2.1.1 t.2.2.2.1 t.2.2.1.2 t.2.2.2.2 t.2.1 := by
  have ok := ((a.audit_iff ..).mp ((a.issue_iff ..).mp h).1).2 _ seen
  exact ⟨ok,a.sound _ _ ok⟩

end Catalog

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
