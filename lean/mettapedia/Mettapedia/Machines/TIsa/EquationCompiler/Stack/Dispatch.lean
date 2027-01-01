module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Sites

/-!
# Return tags that survive placement in a word

A path code, a position in the source list and a label assigned in
order of discovery all implement the same control transfer. A table
needs room for the number of sites, independent of how deep each
site is. Giving new names consecutive labels in a growing list leaves
previous labels unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m : Nat} {f : FunctionBody m}

inductive Route where
  | binary
  | table
  | named (names : List Path)

section Labels

variable {α : Type} [DecidableEq α]

/-- The suffix including the first occurrence of p. A missing name
has label zero, so it cannot be used as a return. -/
def suffixLabel (names : List α) (p : α) := names.length - names.idxOf p

theorem suffix_pos {names : List α} {p : α} :
    0 < suffixLabel names p ↔ p ∈ names := by
  rw [suffixLabel,← List.idxOf_lt_length_iff]
  omega

theorem suffix_inj {names : List α} {p q : α}
    (pos : 0 < suffixLabel names p) (eq : suffixLabel names p = suffixLabel names q) :
    p = q := by
  apply (List.idxOf_inj (suffix_pos.mp pos)).mp
  unfold suffixLabel at pos eq
  omega


end Labels

def Route.raw (scheme : Route) (f : FunctionBody m) (p : Path) : Nat :=
  match scheme with
  | .binary => number p
  | .table => dense (sites f) p.reverse
  | .named names => suffixLabel names p

def Route.tag (r : Route) (f : FunctionBody m) (p : Path) : Word :=
  BitVec.ofNat 64 (r.raw f p)

def Admitted (r : Route) (f : FunctionBody m) :=
  ∀ p, p.reverse ∈ sites f → 0 < r.raw f p ∧ r.raw f p < 2^64

theorem packed (enough : (sites f).length < 2^64) : Admitted .table f :=
  fun _ mem => ⟨(dense_bounds mem).1,(dense_bounds mem).2.trans_lt enough⟩

theorem named_iff {names : List Path} (room : names.length < 2^64) :
    Admitted (.named names) f ↔ ∀ p, p.reverse ∈ sites f → p ∈ names := by
  refine ⟨fun ok p mem => suffix_pos.mp (ok p mem).1,fun all p mem => ?_⟩
  exact ⟨suffix_pos.mpr (all p mem),lt_of_le_of_lt (Nat.sub_le ..) room⟩

theorem binary_iff :
    Admitted .binary f ↔ ∀ p ∈ sites f, p.length < 64 := by
  constructor
  · intro ok p h
    simpa using (fits_iff _).mp (ok p.reverse (by simpa using h)).2
  · intro short p mem
    exact ⟨positive p,(fits_iff p).mpr (by simpa using short _ mem)⟩

theorem Route.injective {r : Route} (ok : Admitted r f) {p q : Path}
    (hp : p.reverse ∈ sites f) (hq : q.reverse ∈ sites f)
    (same : r.tag f p = r.tag f q) : p = q := by
  have eq := congrArg BitVec.toNat same
  rw [Route.tag,Route.tag,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ok _ hp).2,Nat.mod_eq_of_lt (ok _ hq).2] at eq
  cases r with
  | binary => exact number_injective eq
  | table =>
    have index : (sites f).idxOf p.reverse = (sites f).idxOf q.reverse := Nat.succ.inj eq
    exact List.reverse_injective ((List.idxOf_inj hp).mp index)
  | named names => exact suffix_inj (names := names) (ok _ hp).1 eq

theorem Route.nonzero {r : Route} (ok : Admitted r f) {p : Path}
    (hp : p.reverse ∈ sites f) : r.tag f p ≠ 0 := by
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [Route.tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ok _ hp).2,show (0 : Word).toNat = 0 from rfl] at h
  exact Nat.ne_of_gt (ok _ hp).1 h

def Route.jump (r : Route) (f : FunctionBody m) (k : Word) : Option (Path × Site m) :=
  match (sites f).find? fun p : Path => r.tag f p.reverse == k with
  | none => none
  | some path => (lookup f path).map fun back => (path.reverse,back)

theorem dispatch {r : Route} (ok : Admitted r f) {p : Path} {k : Site m}
    (there : lookup f p.reverse = some k) :
    r.tag f p ≠ 0 ∧ r.jump f (r.tag f p) = some (p,k) := by
  have mem := (listed there).1
  refine ⟨Route.nonzero ok mem,?_⟩
  let test := fun q : Path => r.tag f q.reverse == r.tag f p
  have good : test p.reverse := by simp [test]
  have selected : (sites f).find? test = some p.reverse := by
    cases chosen : (sites f).find? test with
    | none => exact ((List.find?_eq_none.mp chosen) _ mem good).elim
    | some q =>
      have hq : q.reverse.reverse ∈ sites f := by simpa using List.mem_of_find?_eq_some chosen
      have qok : test q := List.find?_some chosen
      have same : q.reverse = p :=
        Route.injective ok hq mem (beq_iff_eq.mp qok)
      exact congrArg some (by rw [← same,List.reverse_reverse])
  unfold Route.jump
  rw [selected]
  simp [there]

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
