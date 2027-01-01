module

public import Mettapedia.Languages.Lean.Spec.ModuleSurface
public import Mettapedia.Languages.Lean.Spec.NameSupport
public import Mettapedia.Languages.Lean.Spec.Versions.Bytes

/-!
# The implicit imports of a byte literal

First characterize exactly which records of a ready environment must
remain after restriction. Then exploit closure under types and whole
inductive blocks. The list operations can be ordinary definitions in a
different prelude. Loading the list family need not load those definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes.Import

open _root_.Lean (Name)
open Lean4Lean Check

variable {E : Env} {k : Constructors} {keep : Name → Bool}
  {n : Name} {T : Expr} {i : ConstInfo}

def select (E : Env) (keep : Name → Bool) : Env :=
  ModuleSurface.view (fun n => if keep n then .body else .absent) E

def required (k : Constructors) : List Name :=
  [natName, natZeroName, natSuccName, `UInt8, `UInt8.ofNat, listNilName, listConsName,
   `Array.mk, `ByteArray, k.pack]

theorem lookup (n : Name) :
    (select E keep).lookup n = if keep n then E.lookup n else none := by
  cases h : E.lookup n <;> cases f : keep n <;>
    simp [select, ModuleSurface.view, h, f, ModuleSurface.read]

theorem plain :
    (select E keep).lookup n = some i ↔ E.lookup n = some i ∧ keep n = true := by
  rw [lookup]
  cases keep n <;> simp

theorem fixed :
    mono (select E keep) n = some T ↔ mono E n = some T ∧ keep n = true := by
  unfold mono constJ
  rw [lookup]
  cases keep n <;> simp

private theorem applied :
    atByte (select E keep) n = some T ↔ atByte E n = some T ∧ keep n = true := by
  unfold atByte constJ
  rw [lookup]
  cases keep n <;> simp

private theorem pair (whole : keep `ByteArray = true) (part : keep `Array.mk = true) :
    resolve (select E keep) = resolve E := by
  simp only [resolve, lookup, whole, part, ↓reduceIte]

private theorem checks (e : Env) (k : Constructors) :
    Ready e k ↔
      resolve e = some k ∧
      e.lookup natName = some natInductInfo ∧
      mono e natZeroName = some NatLitArith.natE ∧
      mono e natSuccName = some (.forallE NatLitArith.natE NatLitArith.natE) ∧
      mono e `UInt8 = some kind ∧
      mono e `UInt8.ofNat = some (.forallE NatLitArith.natE byte) ∧
      atByte e listNilName = some list ∧
      atByte e listConsName = some (.forallE byte (.forallE list list)) ∧
      atByte e `Array.mk = some (.forallE list (array k)) ∧
      mono e `ByteArray = some kind ∧
      mono e k.pack = some (.forallE (array k) bytes) := by
  rw [← check_iff]
  simp only [check, Bool.and_eq_true, resolved_iff, foundB_iff, decide_eq_true_eq, and_assoc]

/-- Exact for arbitrary sets of retained names, including a complete miss.
Restriction can never make a bad signature usable. -/
theorem ready_iff :
    Ready (select E keep) k ↔ Ready E k ∧ ∀ n ∈ required k, keep n = true := by
  constructor
  · intro ok
    have family := (fixed.mp ok.result).2
    have ctor := (applied.mp ok.arrayMk).2
    have now := checks _ _ |>.mp ok
    rw [pair family ctor] at now
    simp only [plain, fixed, applied] at now
    simp only [checks, required, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
      false_implies, implies_true, and_true]
    grind only
  · rintro ⟨ok, all⟩
    have family := all `ByteArray (by simp [required])
    have ctor := all `Array.mk (by simp [required])
    rw [checks, pair family ctor]
    simp only [plain, fixed, applied]
    simp only [checks] at ok
    simp only [required, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
      false_implies, implies_true, and_true] at all
    grind only

/-- Selection by a loader that includes explicit type dependencies and
all members of each selected inductive block. The two directions for
constructors use, respectively, the family's record and the child's. -/
structure Closed (E : Env) (keep : Name → Bool) : Prop where
  types : ∀ {n c}, E.lookup n = some c → keep n = true →
    c.type.NamesIn (fun x => keep x = true)
  block : ∀ {n a u t p i r families ctors recFlag reflFlag flag},
    E.lookup n = some (.inductInfo a u t p i r families ctors recFlag reflFlag flag) →
    keep n = true → ∀ c ∈ ctors, keep c = true
  family : ∀ {n a u t owner pos p fields flag},
    E.lookup n = some (.ctorInfo a u t owner pos p fields flag) →
    keep owner = true → keep n = true

private theorem type_reads (closed : Closed E keep) (seen : keep n = true)
    (h : mono E n = some T) : T.NamesIn (fun x => keep x = true) := by
  unfold mono constJ at h
  split at h
  · rename_i c found
    split at h
    · cases h
      exact (Expr.namesIn_instL ..).mpr (closed.types found seen)
    · contradiction
  · contradiction

private theorem classes (closed : Closed E keep) (ok : Ready E k)
    (whole : keep `ByteArray = true) : keep k.pack = true ∧ keep `Array.mk = true := by
  have found := ok.constructors
  unfold resolve at found
  split at found
  · rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ first second
    cases found
    have pack := closed.block first whole _ (List.mem_singleton_self _)
    have seen := type_reads closed pack ok.pack
    exact ⟨pack, closed.family second seen.1.1⟩
  · contradiction

/-- Four explicit roots suffice. All the remaining dependencies follow
from the actual records, including the constructor chosen by this file. -/
theorem roots (closed : Closed E keep) :
    Ready (select E keep) k ↔ Ready E k ∧ keep `UInt8.ofNat = true ∧
      keep `ByteArray = true ∧ keep listNilName = true ∧ keep listConsName = true := by
  rw [ready_iff]
  constructor
  · rintro ⟨ok, all⟩
    exact ⟨ok, all _ (by simp [required]), all _ (by simp [required]),
      all _ (by simp [required]), all _ (by simp [required])⟩
  · rintro ⟨ok, ofNat, whole, nil, cons⟩
    obtain ⟨pack, ctor⟩ := classes closed ok whole
    have nat : keep natName = true := (type_reads closed ofNat ok.fromNat).1
    have elem : keep `UInt8 = true := (type_reads closed ofNat ok.fromNat).2
    have zero := closed.block ok.nat nat natZeroName (by simp)
    have succ := closed.block ok.nat nat natSuccName (by simp)
    refine ⟨ok, ?_⟩
    simp [required, ofNat, whole, nil, cons, pack, ctor, nat, elem, zero, succ]

/-- The selected theory elaborates exactly the same bytes and only
when every demanded name is present. The criterion is independent of
the payload, including the empty literal. -/
theorem elaborate_selected {r : Revision} {xs : List UInt8} {value : Expr}
    (closed : Closed E keep) :
    elaborate r (select E keep) xs = some value ↔
      elaborate r E xs = some value ∧ keep `UInt8.ofNat = true ∧
        keep `ByteArray = true ∧ keep listNilName = true ∧ keep listConsName = true := by
  rw [elaborate_iff, elaborate_iff]
  constructor
  · rintro ⟨rev, k, ok, exactValue⟩
    obtain ⟨ready, support⟩ := (roots closed).mp ok
    exact ⟨⟨rev,k,ready,exactValue⟩,support⟩
  · rintro ⟨⟨rev,k,ready,exactValue⟩,support⟩
    exact ⟨rev,k,(roots closed).mpr ⟨ready,support⟩,exactValue⟩

theorem selected_typed {xs : List UInt8} {value : Expr}
    {pg : ProjGuardPolicy} {eqs : Equation → Prop} {Γ : List LocalDecl}
    (closed : Closed E keep) (h : elaborate .v438 E xs = some value)
    (ofNat : keep `UInt8.ofNat = true) (whole : keep `ByteArray = true)
    (nil : keep listNilName = true) (cons : keep listConsName = true) :
    TypedHasType true pg (select E keep) eqs 0 .safe Γ value bytes :=
  elaborate_typed ((elaborate_selected closed).mpr ⟨h,ofNat,whole,nil,cons⟩)

end Mettapedia.Languages.Lean.Spec.Revision.Bytes.Import
