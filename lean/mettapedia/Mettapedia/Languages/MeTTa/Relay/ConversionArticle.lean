module

public import Mettapedia.Languages.MeTTa.Relay.CheckedApplication

/-!
# Replaying conversion at a declared type

Check both endpoints with their written domains, then compare them at
the same erased type in the cumulative tower with natural numbers.
Erasing domains before formation can turn an ill-typed source into a
reflexive comparison. Nonacceptance includes exhausted reduction; it
does not by itself prove inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConversionArticle

open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax TypedEquality TypedEquality.Normalization
open TowerNumbersModel ExecutableTowerNumbersWeakHead

abbrev Input := Raw Tower.Head

variable (level : LevelExpr ℕ)

def compareAt {n : ℕ} (budget : ℕ)
    (Γ : ExecutableWrittenChecking.SourceContext Tower.Head n)
    (x y T : ATm Tower.Head n) : Bool :=
  acceptsSource level budget Γ x T && acceptsSource level budget Γ y T &&
    ExecutableConversion.accepts (rules level) (reducer level) budget Γ.erase
      x.erase y.erase T.erase

def accepts (budget : ℕ) (x y T : Input) : Bool :=
  match decode 0 x, decode 0 y, decode 0 T with
  | some a, some b, some A => compareAt level budget .nil a b A
  | _,_,_ => false

theorem compareAt_sound {n budget : ℕ}
    {Γ : ExecutableWrittenChecking.SourceContext Tower.Head n}
    {x y T : ATm Tower.Head n} (yes : compareAt level budget Γ x y T = true) :
    ATyped (rules level) Γ.erase x T.erase ∧ ATyped (rules level) Γ.erase y T.erase ∧
    Equal (rules level) Γ.erase x.erase y.erase T.erase := by
  simp only [compareAt,Bool.and_eq_true] at yes
  obtain ⟨⟨a,b⟩,eq⟩ := yes
  have tx := acceptsSource_sound level a
  have ty := acceptsSource_sound level b
  have cf := (acceptsSource_formation level a).1.erase
  have compared := ExecutableConversion.accepts_derivation _ _ eq
  exact ⟨tx,ty, Algorithm.sound (S := setting level (fun _ => 0))
    (facts level) (roots level) (heads level) (algebra level) compared cf tx.erase ty.erase⟩

/-- An accepted comparison has intrinsic representatives, formation
of the written type and both written terms, and typed equality. -/
theorem accepts_sound {budget : ℕ} {x y T : Input}
    (yes : accepts level budget x y T = true) :
    ∃ (a b A : ATm Tower.Head 0) (u : Tower.Head),
      encode a = x ∧ encode b = y ∧ encode A = T ∧
      (rules level).isUniverse u ∧ ATyped (rules level) .nil A (.head u) ∧
      ATyped (rules level) .nil a A.erase ∧ ATyped (rules level) .nil b A.erase ∧
      Equal (rules level) .nil a.erase b.erase A.erase := by
  unfold accepts at yes
  split at yes
  next a b A hx hy ht =>
    have formed := (acceptsSource_formation level
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1).2
    obtain ⟨u,univ,typing⟩ := formed
    exact ⟨a,b,A,u,encode_decode hx,encode_decode hy,encode_decode ht,
      univ,typing,compareAt_sound level yes⟩
  next => contradiction

end Mettapedia.Languages.MeTTa.Relay.ConversionArticle
