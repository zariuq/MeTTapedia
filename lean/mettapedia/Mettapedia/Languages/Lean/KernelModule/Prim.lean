module

public import Mettapedia.Languages.Lean.KernelModule.Row

/-!
# The primitive heads

`KernelPrim`'s heads compute on unary naturals, Booleans and name codes: comparison, equality and
addition of naturals, the Boolean connectives, equality of codes and membership of a code in a
list. Codes are compared as codes; `Read.name_eqB` turns that into the equality of the names the
host's table gives them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

namespace Prim

def natCmp : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.cmp w = some (compare A B)
  | _, _ => False

def natEq : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.bool w = some (decide (A = B))
  | _, _ => False

def natAdd : HeadSpec
  | [a, b], w => ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.nat w = some (A + B)
  | _, _ => False

def boolAnd : HeadSpec
  | [a, b], w => ∀ A B, Read.bool a = some A → Read.bool b = some B → Read.bool w = some (A && B)
  | _, _ => False

def boolOr : HeadSpec
  | [a, b], w => ∀ A B, Read.bool a = some A → Read.bool b = some B → Read.bool w = some (A || B)
  | _, _ => False

def boolNot : HeadSpec
  | [a], w => ∀ A, Read.bool a = some A → Read.bool w = some (!A)
  | _, _ => False

def nameEq : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.code a = some A → Read.code b = some B → Read.bool w = some (decide (A = B))
  | _, _ => False

def namesHas : HeadSpec
  | [l, n], w =>
    ∀ L N, Read.codes l = some L → Read.code n = some N → Read.bool w = some (decide (N ∈ L))
  | _, _ => False

/-- The primitive heads have their specifications. -/
class Heads (S : KernelModule.Heads) : Prop where
  natCmp : S "nat.cmp" = Prim.natCmp
  natEq : S "nat.eq" = Prim.natEq
  natAdd : S "nat.add" = Prim.natAdd
  boolAnd : S "bool.and" = Prim.boolAnd
  boolOr : S "bool.or" = Prim.boolOr
  boolNot : S "bool.not" = Prim.boolNot
  nameEq : S "name.eq" = Prim.nameEq
  namesHas : S "names.has" = Prim.namesHas

theorem compare_succ (a b : ℕ) : compare (a + 1) (b + 1) = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]

theorem eq_compare_iff (a b : ℕ) : (Ordering.eq = compare a b) ↔ a = b := by
  rw [eq_comm, compare_eq_iff_eq]

theorem lt_compare_iff (a b : ℕ) : (Ordering.lt = compare a b) ↔ a < b := by
  rw [eq_comm, compare_lt_iff_lt]

theorem gt_compare_iff (a b : ℕ) : (Ordering.gt = compare a b) ↔ b < a := by
  rw [eq_comm, compare_gt_iff_gt]

end Prim

set_option hygiene false in
/-- Rewrite the primitive heads to their specifications, and unfold those. -/
macro "prim_heads" : tactic => `(tactic| try simp only [Prim.Heads.natCmp (S := S),
  Prim.Heads.natEq (S := S), Prim.Heads.natAdd (S := S), Prim.Heads.boolAnd (S := S),
  Prim.Heads.boolOr (S := S), Prim.Heads.boolNot (S := S), Prim.Heads.nameEq (S := S),
  Prim.Heads.namesHas (S := S), Prim.natCmp, Prim.natEq, Prim.natAdd, Prim.boolAnd, Prim.boolOr,
  Prim.boolNot, Prim.nameEq, Prim.namesHas] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels}

theorem «NAT-CMP-ZZ» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-CMP-ZZ") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-CMP-ZS» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-CMP-ZS") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-CMP-SZ» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-CMP-SZ") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-CMP-SS» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-CMP-SS") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-EQ-EQ» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-EQ-EQ") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-EQ-LT» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-EQ-LT") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-EQ-GT» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-EQ-GT") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-ADD-Z» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-ADD-Z") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAT-ADD-S» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAT-ADD-S") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «AND-T» [Prim.Heads S] : ValSoundW S H (kernel_row% "AND-T") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «AND-F» [Prim.Heads S] : ValSoundW S H (kernel_row% "AND-F") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «OR-T» [Prim.Heads S] : ValSoundW S H (kernel_row% "OR-T") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «OR-F» [Prim.Heads S] : ValSoundW S H (kernel_row% "OR-F") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NOT-T» [Prim.Heads S] : ValSoundW S H (kernel_row% "NOT-T") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NOT-F» [Prim.Heads S] : ValSoundW S H (kernel_row% "NOT-F") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-NN» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-NN") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-NO» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-NO") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-NI» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-NI") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-ON» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-ON") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-OO» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-OO") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-OI» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-OI") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-IN» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-IN") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-IO» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-IO") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAME-EQ-II» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAME-EQ-II") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAMES-HAS-NIL» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAMES-HAS-NIL") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAMES-HAS-HIT» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAMES-HAS-HIT") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

theorem «NAMES-HAS-NEXT» [Prim.Heads S] : ValSoundW S H (kernel_row% "NAMES-HAS-NEXT") := by
  row_intro; prim_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff]

end Rows

end Mettapedia.Languages.Lean.KernelModule
