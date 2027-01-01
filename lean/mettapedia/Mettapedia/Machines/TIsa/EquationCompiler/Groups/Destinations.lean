module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Linking

/-!
# The destination word of a group

Zero enters the main function. All other entries and all return sites
use a common finite table. A return site includes the function that
owns its binder as well as the path inside that function. The table
may be numbered in order of discovery after register placement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Path suffixLabel suffix_pos suffix_inj catalog catalog_mem catalog_count)

inductive Destination (F : Type) where
  | start (callee : F)
  | resume (owner : F) (path : Path)
  deriving DecidableEq

variable {F : Type} {sig : Signature F} {code : Family sig}

def points (code : Family sig) (f : F) : List (Destination F) :=
  .start f :: (Stack.sites (code f)).map (fun p => .resume f p.reverse)

def controlPoints (code : Family sig) := sig.names.flatMap (points code)

theorem entry (code : Family sig) (f : F) : .start f ∈ controlPoints code :=
  List.mem_flatMap.mpr ⟨f,sig.defined f,List.mem_cons_self⟩

theorem return_site {f : F} {p : Path} {k : Stack.ReturnSite (Transfer sig)}
    (there : Stack.lookup (code f) p.reverse = some k) :
    .resume f p ∈ controlPoints code :=
  List.mem_flatMap.mpr ⟨f,sig.defined f,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨p.reverse,(Stack.listed there).1,by simp⟩)⟩

def depth (code : Family sig) := maximum (fun f => Stack.capacity (code f)) sig.names

theorem fits_depth {f : F} {p : Path} {k : Stack.ReturnSite (Transfer sig)}
    (there : Stack.lookup (code f) p = some k) :
    k.depth ≤ depth code :=
  (Stack.listed there).2.trans ((maximum_iff (fun f => Stack.capacity (code f))
    sig.names (depth code)).mp le_rfl _ (sig.defined f))

variable [DecidableEq F]

/-- Basic blocks may be ordered differently from their labels. -/
structure Table (code : Family sig) where
  keys : List (Destination F)
  width : keys.length < 2^64
  covers : ∀ t ∈ controlPoints code, t ≠ .start sig.main → t ∈ keys

def Table.make (code : Family sig) (refs : List (Destination F))
    (complete : ∀ t ∈ controlPoints code, t ≠ .start sig.main → t ∈ refs)
    (room : refs.toFinset.card < 2^64) : Table code :=
  ⟨catalog refs,by rw [catalog_count];exact room,fun t mem other =>
    catalog_mem.mpr (.inl (complete t mem other))⟩

def Table.raw (table : Table code) (t : Destination F) :=
  if t = .start sig.main then 0 else suffixLabel table.keys t

def Table.word (table : Table code) (t : Destination F) : Word :=
  BitVec.ofNat 64 (table.raw t)

def Table.jump (table : Table code) (target : Word) : Option (Destination F) :=
  (controlPoints code).find? fun k => table.word k == target

theorem Table.small (table : Table code) (t : Destination F) :
    table.raw t < 2^64 := by
  rw [raw]
  split
  · decide
  · exact lt_of_le_of_lt (Nat.sub_le ..) table.width

theorem Table.decode (table : Table code) (t : Destination F) :
    (table.word t).toNat = table.raw t := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (table.small t)]

theorem Table.first (table : Table code) :
    table.word (.start sig.main) = 0 := by simp [word,raw]

theorem Table.nonzero (table : Table code) {x : Destination F}
    (mem : x ∈ controlPoints code) (other : x ≠ .start sig.main) :
    table.word x ≠ 0 := by
  have pos := suffix_pos.mpr (table.covers _ mem other)
  intro z
  have eq := table.decode x
  rw [z,raw,ite_eq_right other,show (0 : Word).toNat = 0 from rfl] at eq
  omega

theorem Table.injective (table : Table code) {x y : Destination F}
    (left : x ∈ controlPoints code) (right : y ∈ controlPoints code)
    (same : table.word x = table.word y) : x = y := by
  by_cases a : x = .start sig.main
  · subst x
    by_contra ne
    exact table.nonzero right (Ne.symm ne) (same.symm.trans table.first)
  by_cases b : y = .start sig.main
  · subst y
    exact (table.nonzero left a (same.trans table.first)).elim
  have rawEq := congrArg BitVec.toNat same
  rw [decode,decode,raw,raw,ite_eq_right a,ite_eq_right b] at rawEq
  exact suffix_inj (suffix_pos.mpr (table.covers _ left a)) rawEq

theorem Table.dispatch (table : Table code) {x : Destination F} (mem : x ∈ controlPoints code) :
    table.jump (table.word x) = some x := by
  rw [jump]
  cases hit : (controlPoints code).find? (fun k => table.word k == table.word x) with
  | none =>
    have fail := (List.find?_eq_none.mp hit) _ mem
    exact (fail (by simp)).elim
  | some y =>
    have holds := List.find?_some hit
    have same : table.word y = table.word x := beq_iff_eq.mp holds
    exact congrArg some (table.injective (List.mem_of_find?_eq_some hit) mem same)

theorem same_path_two_owners (table : Table code) {p : Path} {f g : F}
    (left : .resume f p ∈ controlPoints code) (right : .resume g p ∈ controlPoints code)
    (different : f ≠ g) : table.word (.resume f p) ≠ table.word (.resume g p) :=
  fun eq => different (Destination.resume.inj (table.injective left right eq)).1

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
