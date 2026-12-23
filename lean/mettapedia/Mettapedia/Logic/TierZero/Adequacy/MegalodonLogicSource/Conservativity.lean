module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.LaterTheories
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.CoreTerms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples

/-!
# The connectives add nothing to the core

`Logic()` defines eight connectives. Each of them has a meaning without any constants: the closed term of its
definition, with the other connectives replaced (`Logic.meaning`). The equations of the page hold for these terms
(`Logic.definitions_hold`).

* `Core.agreement`: `HOL()`, as it is read from the file, derives a sequent exactly when the kernel accepts it in the
  empty environment.
* `Logic.conservative`: a sequent that is written with the operations of the core is derived by `Logic()` exactly when
  `HOL()` derives it.
* `Logic.true_of_derives`: what `Logic()` derives is true in every model without constants. So it does not derive
  `False` (`Logic.falsity_not_derived`).

There is no such theorem for the set theory. Its axioms are not theorems of the core, and that they are consistent is
not claimed.
-/

@[expose] public section

set_option autoImplicit false
-- one of the two theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx)
open GuardedPremises (Query)
open FamilyFormation (Equality EqualityLaw DerivesWith reconstructed)

variable {ks : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {d : Nat} {environment : Environment}

/-! ## The core -/

/-- Without constants and known theorems there is nothing to store. -/
theorem stores_nothing {D : Query Judged (noNames ks (Params d)) → Prop} (closed : Closed D)
    (equality : Equality (js := judgments) D) :
    Stores {} D (fun _ c => (no_constants c).elim : Written (noNames ks (Params d)) {}) where
  closed := closed
  equality := equality
  definition c := (no_constants c).elim
  known _ _ found := nomatch found

namespace Core

/-- The core alone: its operations, over `d` type variables and the kernel's base types, and no other names. -/
abbrev frame (d : Nat) := noNames [] (Params d)

/-- The terms of the core. -/
abbrev T (Γ : List (Srt d)) (s : Srt d) := MegalodonLogicSource.T (frame d) Γ s

/-- The kernel's term for a term of the core. -/
abbrev code {Γ : List (Srt d)} {s : Srt d} (t : T Γ s) : Tm := write (calls []) t

/-- What the core derives from hypotheses in a context, by the lines of the file and those of equality. -/
abbrev Derives (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Srt d)} (hs : List (T Γ prop))
    (p : T Γ prop) : Prop :=
  DerivesWith (reconstructed signature) (frame d) C EqualityLaw ⟨Γ, hs.map «theorem», «theorem» p⟩

/-- The core states the empty environment. -/
def transcription : Transcription [] rules {} [] where
  lines := []
  labels := []
  read := core_read
  admitted := empty_admitted
  dictionary := ⟨.nil, .nil, by decide, rfl⟩
  transcribed := .nil
  definitions k := k.elim0
  theorems _ mem := nomatch mem

/-- **`HOL()` is the logic of the kernel without constants and known theorems.** -/
theorem agreement (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)} (hs : List (T (Γ.map sort) prop))
    (p : T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Derives C hs p ↔ Accepts {} ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  transcription.agreement C hs p plain

end Core

/-! ## The meanings of the connectives -/

/-- Terms whose codes compute to the same term are convertible. -/
theorem alike_of_normal {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {m n : STerm environment Δ a} {u v : Tm}
    (one : Codes m u) (two : Codes n v) (finishes : Tm.normalize 10 u = some ((Tm.normalize 10 u).getD blank))
    (same : Tm.normalize 10 v = some ((Tm.normalize 10 u).getD blank)) : Alike m n := by
  obtain ⟨pure, rfl⟩ := one
  obtain ⟨pure', rfl⟩ := two
  obtain ⟨m', reads, steps, -⟩ :=
    follows_of_pass (R := fun t s => Reads environment (generic d) [] t s) (fun h => h.pass) finishes (reads_erase pure)
  obtain ⟨n', reads', steps', -⟩ :=
    follows_of_pass (R := fun t s => Reads environment (generic d) [] t s) (fun h => h.pass) same (reads_erase pure')
  obtain rfl := reads.unique_at reads'
  exact (Alike.of_conv (conv_of_many steps)).trans (Alike.of_conv (conv_of_many steps')).symm

namespace Logic

/-- **The closed definitions of the connectives**, over the empty environment. -/
def meaning : Meanings (frame d) {}
  | .name n => nomatch n
  | .operation ⟨0, _⟩ _ => kernel! (.all (.imp (.var .vz) (.var .vz)) : STerm (d := d) {} [] .prop)
  | .operation ⟨1, _⟩ _ => kernel! (.all (.var .vz) : STerm (d := d) {} [] .prop)
  | .operation ⟨2, _⟩ _ =>
    kernel! (.lam (.imp (.var .vz) (.all (.var .vz))) : STerm (d := d) {} [] (.arr .prop .prop))
  | .operation ⟨3, _⟩ _ => kernel! (.lam (.lam (.all (.imp
      (.imp (.var (.vs (.vs .vz))) (.imp (.var (.vs .vz)) (.var .vz))) (.var .vz)))) :
        STerm (d := d) {} [] (.arr .prop (.arr .prop .prop)))
  | .operation ⟨4, _⟩ _ => kernel! (.lam (.lam (.all (.imp (.imp (.var (.vs (.vs .vz))) (.var .vz))
      (.imp (.imp (.var (.vs .vz)) (.var .vz)) (.var .vz))))) :
        STerm (d := d) {} [] (.arr .prop (.arr .prop .prop)))
  | .operation ⟨5, _⟩ _ => kernel! (.lam (.lam (.all (.imp
      (.imp (.imp (.var (.vs (.vs .vz))) (.var (.vs .vz)))
        (.imp (.imp (.var (.vs .vz)) (.var (.vs (.vs .vz)))) (.var .vz))) (.var .vz)))) :
        STerm (d := d) {} [] (.arr .prop (.arr .prop .prop)))
  | .operation ⟨6, _⟩ τ =>
    let a : Simple d := kind (τ (kernel! A₁))
    kernel! (.lam (.lam (.all (.imp
      (.app (.app (.var .vz) (.var (.vs (.vs .vz)))) (.var (.vs .vz)))
      (.app (.app (.var .vz) (.var (.vs .vz))) (.var (.vs (.vs .vz))))))) :
        STerm (d := d) {} [] (.arr a (.arr a .prop)))
  | .operation ⟨7, _⟩ τ =>
    let a : Simple d := kind (τ (kernel! A₁))
    kernel! (.lam (.all (.imp (.all (.imp (.app (.var (.vs (.vs .vz))) (.var .vz)) (.var (.vs .vz)))) (.var .vz))) :
      STerm (d := d) {} [] (.arr (.arr a .prop) .prop))
  | .operation ⟨k + 8, h⟩ _ => (Nat.not_lt_of_le (Nat.le_add_left 8 k) h).elim

theorem pure_meaning : ∀ y : Symbol (frame d), Pure (meaning y)
  | .name n => nomatch n
  | .operation ⟨0, _⟩ _ => ⟨trivial, trivial⟩
  | .operation ⟨1, _⟩ _ => trivial
  | .operation ⟨2, _⟩ _ => ⟨trivial, trivial⟩
  | .operation ⟨3, _⟩ _ => ⟨.intro trivial ⟨trivial, trivial⟩, trivial⟩
  | .operation ⟨4, _⟩ _ => ⟨.intro trivial trivial, .intro trivial trivial, trivial⟩
  | .operation ⟨5, _⟩ _ => ⟨.intro (.intro trivial trivial) ⟨.intro trivial trivial, trivial⟩, trivial⟩
  | .operation ⟨6, _⟩ _ =>
    ⟨.intro (.intro trivial trivial) trivial, .intro (.intro trivial trivial) trivial⟩
  | .operation ⟨7, _⟩ _ => ⟨.intro (.intro trivial trivial) trivial, trivial⟩
  | .operation ⟨k + 8, h⟩ _ => (Nat.not_lt_of_le (Nat.le_add_left 8 k) h).elim

/-- The kernel's terms for them. -/
def bodies : Heads (frame d) := fun y => erase (meaning y)

theorem codes_bodies (y : Symbol (frame d)) : Codes (meaning y) (bodies y) := ⟨pure_meaning y, rfl⟩

/-- An equation of the page holds for the meanings of the connectives: both sides have the same normal form. -/
local macro "meaning_line " theory:term : term =>
  `(equational_valid _ $theory pure_meaning _ _ fun _ _ => alike_of_normal (codes_write codes_bodies _)
    (codes_write codes_bodies _) (by kernel_rfl) (by kernel_rfl))

/-- **The eight equations of the page hold for the closed definitions**, in every simply typed logic without
constants. -/
theorem definitions_hold {E : Sequents {} d} (theory : Theory {} E) {C : GuardedPremises.Interpretation (frame d)} :
    ∀ r ∈ definitions (more := []) (rs := rs), r.Holds (frame d) C (Valid E meaning) :=
  List.forall_mem_cons.mpr ⟨meaning_line theory, List.forall_mem_cons.mpr ⟨meaning_line theory,
    List.forall_mem_cons.mpr ⟨meaning_line theory, List.forall_mem_cons.mpr ⟨meaning_line theory,
    List.forall_mem_cons.mpr ⟨meaning_line theory, List.forall_mem_cons.mpr ⟨meaning_line theory,
    List.forall_mem_cons.mpr ⟨meaning_line theory, List.forall_mem_cons.mpr ⟨meaning_line theory,
    fun _ mem => nomatch mem⟩⟩⟩⟩⟩⟩⟩⟩

/-- **What `Logic()` derives holds in every simply typed logic without constants**, when the connectives have their
definitions as meanings. -/
theorem valid_of_derives {E : Sequents {} d} (theory : Theory {} E) {C : GuardedPremises.Interpretation (frame d)}
    {Γ : List (Srt d)} {hs : List (T Γ prop)} {p : T Γ prop} (derived : Derives C hs p) :
    Valid E meaning ⟨Γ, hs.map «theorem», «theorem» p⟩ :=
  sound theory pure_meaning lines_read (definitions_hold theory) ((FamilyFormation.equality_iff _).mpr valid_equality)
    derived

/-! ## Consequences -/

/-- **`Logic()` derives nothing new about the core.** A sequent that is written with the operations of the core is
derived by `Logic()` exactly when `HOL()` derives it. -/
theorem conservative (C : GuardedPremises.Interpretation (frame d))
    (C' : GuardedPremises.Interpretation (Core.frame d)) {Γ : List (Simple d)}
    (hs : List (Core.T (Γ.map sort) prop)) (p : Core.T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Derives C (hs.map included) (included p) ↔ Core.Derives C' hs p := by
  refine Iff.trans ⟨fun derived => ?_, fun accepted => ?_⟩ (Core.agreement C' hs p plain).symm
  · have found := accepts_of_valid codes_bodies (valid_of_derives (accepted_theory empty_admitted.checked) derived)
    rw [write_included, List.map_map] at found
    have same : hs.map (write bodies ∘ included) = hs.map Core.code :=
      List.map_congr_left fun q _ => write_included _ q
    exact (congrArg (fun H => Accepts {} ⟨d, Γ.map reify, H⟩ (Core.code p)) same).mp found
  · have logic := transcription.presents C
    have equality := logic.stores.equality
    refine derived_of_accepts empty_admitted.checked (stores_nothing logic.stores.closed equality) logic.weaken
      ?_ (shown_included equality p (plain p (.head _))) accepted
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun q mem =>
      shown_included equality q (plain q (.tail _ mem))))

/-- **What `Logic()` derives is true in every model without constants**, when the connectives have their definitions as
meanings. -/
theorem true_of_derives {M : MegalodonLogicSource.Interpretation {} d} (interprets : Interprets {} M)
    {C : GuardedPremises.Interpretation (frame d)} {Γ : List (Srt d)} {hs : List (T Γ prop)} {p : T Γ prop}
    (derived : Derives C hs p) : TrueIn M (Γ.map kind) (hs.map (mean meaning)) (mean meaning p) :=
  (valid_of_derives (interprets.theory empty_admitted.checked) derived).proved rfl

/-- **`Logic()` does not derive `False`.** -/
theorem falsity_not_derived (C : GuardedPremises.Interpretation (frame d)) :
    ¬ Derives (Γ := []) C [] falsity := fun derived =>
  true_of_derives (standard_interprets fun _ => PUnit) derived (fun v => nomatch v) (fun v => nomatch v)
    (fun _ mem => nomatch mem) (ULift.up False) trivial

end Logic

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
