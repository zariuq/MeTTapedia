module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.OpaqueRelatorExtension
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeWireData

/-!
# Reading literal data modulo native relator conversion

No normalization of general programs is assumed. The literal image is
rigid for parallel reduction; common reducts therefore make any
successful certificate of a literal representative unambiguous. The
witness is supplied to the executable checker, not searched for by it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeWireRelatorReflection

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeWireData NativeRelatorConversionParallel NativeRelatorConversionCompletion

variable {n : ℕ}

private theorem const_fixed {d : DeclName} {u : Tower.Tm n} (p : Par (.const d) u) :
    u = .const d := by cases p; rfl

private theorem binary_fixed {d : DeclName} {x y u : Tower.Tm n}
    (fx : ∀ {v}, Par x v → v = x) (fy : ∀ {v}, Par y v → v = y)
    (p : Par (.app (.app (.const d) x) y) u) :
    u = .app (.app (.const d) x) y := by
  cases p with
  | app f a =>
    cases f with
    | app c b => rw [const_fixed c, fx b, fy a]

mutual

theorem literal_fixed (x : Wire) {u : Tower.Tm n} (p : Par (encode x) u) :
    u = encode x := by
  cases x with
  | symbol _ | string _ | natural _ =>
    simp only [encode] at p ⊢
    exact const_fixed p
  | application name xs =>
    simp only [encode] at p ⊢
    exact binary_fixed const_fixed (list_fixed xs) p
termination_by sizeOf x

theorem list_fixed (xs : List Wire) {u : Tower.Tm n} (p : Par (encodeList xs) u) :
    u = encodeList xs := by
  cases xs with
  | nil =>
    simp only [encodeList] at p ⊢
    exact const_fixed p
  | cons x xs =>
    simp only [encodeList] at p ⊢
    exact binary_fixed (literal_fixed x) (list_fixed xs) p
termination_by sizeOf xs

end

theorem reduced_literal (x : Wire) {u : Tower.Tm n} (p : ParStar (encode x) u) :
    u = encode x := by
  induction p with
  | refl => rfl
  | tail _ step ih => exact literal_fixed x (ih ▸ step)

theorem literal_conv_iff (x y : Wire) :
    AuthoredConv (encode (n := n) x) (encode y) ↔ x = y := by
  constructor
  · intro conv
    obtain ⟨_, hx, hy⟩ := conversion_join conv
    exact encode_injective ((reduced_literal x hx).symm.trans (reduced_literal y hy))
  · rintro rfl
    exact .refl _

/-- A submitted payload, with an untrusted finite derivation. -/
structure Claim (n : ℕ) where
  wire : Wire
  evidence : NativeRelatorConversionChecking.Code n

def read (t : Tower.Tm n) (claim : Claim n) : Option Wire :=
  if NativeRelatorConversionChecking.check claim.evidence t (encode claim.wire)
  then some claim.wire else none

theorem read_sound {t : Tower.Tm n} {claim : Claim n} {x : Wire}
    (ok : read t claim = some x) : AuthoredConv t (encode x) := by
  unfold read at ok
  split at ok
  · cases Option.some.inj ok
    exact NativeRelatorConversionChecking.check_sound ‹_›
  · contradiction

theorem read_iff (t : Tower.Tm n) (x : Wire) :
    (∃ claim, read t claim = some x) ↔ AuthoredConv t (encode x) := by
  constructor
  · rintro ⟨_, ok⟩
    exact read_sound ok
  · intro conv
    obtain ⟨code, valid⟩ := NativeRelatorConversionChecking.conversion_iff_checked.mp conv
    exact ⟨⟨x, code⟩, by simp only [read, valid, ite_true]⟩

theorem same_wire {t u : Tower.Tm n} {a b : Claim n} {x y : Wire}
    (same : AuthoredConv t u) (first : read t a = some x) (second : read u b = some y) :
    x = y := by
  apply (literal_conv_iff (n := n) x y).mp
  exact .trans _ _ _ (.symm _ _ (read_sound first)) (.trans _ _ _ same (read_sound second))

/-- Reindexing preserves existence of valid evidence. It need not
preserve the particular submitted derivation or its size. -/
theorem read_subst {m : ℕ} (σ : Sub Tower.Head n m)
    {t : Tower.Tm n} {a : Claim n} {x : Wire} (ok : read t a = some x) :
    ∃ b, read (subst σ t) b = some x := by
  apply (read_iff _ _).mpr
  simpa only [subst_encode] using (read_sound ok).substitute σ

theorem literal (x : Wire) :
    read (encode (n := n) x) ⟨x, .refl (encode x)⟩ = some x := by
  simp [read, NativeRelatorConversionChecking.check,
    StructuralConversionCode.Code.check, StructuralConversionCode.Code.decode]

theorem projected (t : Tower.Tm n) (x : Wire) :
    read (.snd (.pair t (encode x))) ⟨x, .single (.betaSigmaSnd t (encode x))⟩ = some x := by
  simp [read, NativeRelatorConversionChecking.check,
    StructuralConversionCode.Code.check, StructuralConversionCode.Code.decode,
    StructuralConversionCode.StepCode.decode]

theorem wrong_literal (t : Tower.Tm n) (x y : Wire) (diff : x ≠ y) (a : Claim n) :
    read (.snd (.pair t (encode x))) a ≠ some y := by
  intro ok
  exact diff (same_wire (.refl _) (projected t x) ok)

theorem read_fixed {t : Tower.Tm n} (fixed : ∀ {u}, Par t u → u = t)
    (miss : decode t = none) (a : Claim n) : read t a = none := by
  cases h : read t a with
  | none => rfl
  | some x =>
    obtain ⟨u, h₁, h₂⟩ := conversion_join (read_sound h)
    have rigid : u = t := by
      clear h₂
      induction h₁ with
      | refl => rfl
      | tail _ step ih => exact fixed (ih ▸ step)
    have e := rigid.symm.trans (reduced_literal x h₂)
    rw [e, decode_encode] at miss
    contradiction

theorem no_open_claim (i : Fin n) (a : Claim n) : read (.var i) a = none :=
  read_fixed (fun h => by cases h; rfl) (native_variable_rejected i) a

/-- The internal argument-list terminator has native data type, but
is never a complete encoded wire. -/
theorem no_nil_claim (a : Claim n) : read (.const nilName) a = none :=
  read_fixed const_fixed (by simp [decode, nilName, symbolPrefix, stringPrefix]) a

theorem decode_exact (t : Tower.Tm n) : ∀ x, decode t = some x → t = encode x := by
  induction t using decode.induct (motive2 := fun t => ∀ xs, decodeList t = some xs → t = encodeList xs) with
  | case1 | case2 | case4 =>
    intro x h
    simp [decode, *] at h
    subst x
    simp [encode]
  | case3 | case5 | case7 =>
    intro x h
    simp [decode, *] at h
  | case6 c tag head args eq ih =>
    intro x h
    obtain ⟨rfl, rfl⟩ := eq
    simp only [decode, and_self, ite_true, Option.map_eq_some_iff] at h
    obtain ⟨xs, ok, rfl⟩ := h
    rw [ih _ ok, encode]
  | case8 t h₁ h₂ h₃ =>
    intro x h
    rw [decode.eq_def] at h
    split at h <;> first | contradiction | solve_by_elim
  | case9 x h =>
    simp [decodeList] at h
    subst x
    simp [encodeList]
  | case10 | case12 =>
    rename_i xs h
    simp [decodeList, *] at h
  | case11 val vals ih jh x h =>
    cases ha : decode val with
    | none => simp [decodeList, ha] at h
    | some a =>
      cases has : decodeList vals with
      | none => simp [decodeList, ha, has] at h
      | some as =>
        simp [decodeList, ha, has] at h
        subst x
        rw [ih _ ha, jh _ has, encodeList]
  | case13 t h₁ h₂ x h =>
    rw [decodeList.eq_def] at h
    split at h <;> first | contradiction | solve_by_elim

/-- No literal decoded by the existing service needs any search.
Moreover every successful conversion certificate agrees with it. -/
theorem conservative {t : Tower.Tm n} {x : Wire} (ok : decode t = some x) :
    read t ⟨x, .refl t⟩ = some x ∧
      ∀ a y, read t a = some y → x = y := by
  rw [decode_exact t x ok]
  exact ⟨literal x, fun _ _ h => same_wire (.refl _) (literal x) h⟩

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeWireRelatorReflection
