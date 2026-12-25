module

public import Mettapedia.Validation.Dedukti.KernelPage
public meta import Mettapedia.Validation.Dedukti.KernelPage
import all Init.Data.Repr

/-!
# A file with two rewrite rules

The two rules compute the sum of two numbers, and the theorem of the file needs `s z + s z` as a length. Dedukti's
kernel page accepts the file (`Vectors.accepted`). Nothing that a file may tell makes the page accept the same term at a
wrong length (`Vectors.not_accepted`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Dedukti.KernelPage

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open DeduktiComputationSource
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule Interpretation commutes associates absorbs
  orthogonal_of_check normal_of_normalTest wellScoped_of_test confluent_of_orthogonal not_conv_of_normal)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (DerivesWith EqualityLaw Instances reconstructed derivesWith_closed)
open FamilyFormation.WrittenOut (T noSorts)
open ParametricDecode (Declarations)
open DeduktiLogicSource (declare)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace Vectors

abbrev nat : LF.Term := .con "nat"
abbrev zero : LF.Term := .con "z"
abbrev succ (n : LF.Term) : LF.Term := .app (.con "s") n
abbrev plus (m n : LF.Term) : LF.Term := .app (.app (.con "plus") m) n
/-- Vectors of the length `n`. -/
abbrev vec (n : LF.Term) : LF.Term := .app (.con "vec") n

/-- `z + y` is `y`, and `s x + y` is `s (x + y)`. In the first rule `y` is the variable `0`, in the second one `y` is
`0` and `x` is `1`. -/
def additions : List RewriteRule :=
  [⟨plus zero (.var 0), .var 0⟩, ⟨plus (succ (.var 1)) (.var 0), succ (plus (.var 1) (.var 0))⟩]

/-- The entries of the file, with the last one first. Nothing is left out in it. -/
def file : List Entry := [
  .statement "w" (vec (succ (succ zero))) (.con "v"),
  .constant "v" (vec (plus (succ zero) (succ zero))),
  .constant "vec" (.pi nat (.srt .type)),
  .rules additions,
  .constant "plus" (.pi nat (.pi nat nat)),
  .constant "s" (.pi nat nat),
  .constant "z" nat,
  .constant "nat" (.srt .type)]

/-- What the file declares before its theorem. -/
def signature : Theory :=
  declare (declare (addRules (declare (declare (declare (declare .empty "nat" (.srt .type) none) "z" nat none) "s"
    (.pi nat nat) none) "plus" (.pi nat (.pi nat nat)) none) additions) "vec" (.pi nat (.srt .type)) none) "v"
      (vec (plus (succ zero) (succ zero))) none

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))} {Θ : Theory}
local notation "nat'" => (constant "nat" : T (names (V := Empty)) [] expr)

/-- `s n` on the page. -/
abbrev succAt (τ : Parameter [] → Ty K Empty) {Γ : List (Ty K Empty)} (n : T (names (V := Empty)) Γ expr) :=
  AppAt τ (constant "s") n
abbrev plusAt (τ : Parameter [] → Ty K Empty) {Γ : List (Ty K Empty)} (m n : T (names (V := Empty)) Γ expr) :=
  AppAt τ (AppAt τ (constant "plus") m) n
abbrev vecAt (τ : Parameter [] → Ty K Empty) (n : T (names (V := Empty)) [] expr) := AppAt τ (constant "vec") n
/-- The two lengths. -/
abbrev sumAt (τ : Parameter [] → Ty K Empty) := vecAt τ (plusAt τ (succAt τ (constant "z")) (succAt τ (constant "z")))
abbrev twoAt (τ : Parameter [] → Ty K Empty) := vecAt τ (succAt τ (succAt τ (constant "z")))

theorem sum_accepted (z : Θ.constType "z" = some nat) (s : Θ.constType "s" = some (.pi nat nat))
    (plus : Θ.constType "plus" = some (.pi nat (.pi nat nat)))
    (family : Θ.constType "vec" = some (.pi nat (.srt .type))) :
    AcceptedType C Θ (.full (vec (Vectors.plus (succ zero) (succ zero))))
      (vec (Vectors.plus (succ zero) (succ zero))) :=
  type_written (.app .con (.app (.app .con (.app .con .con)) (.app .con .con))) .type (kernel! answer (C := C) (Θ := Θ)
    (question% "Sum") plain (kernel! (nat', con "z", con "s", con "plus", con "vec", ()))
    (fun τ => sortedAt τ (sumAt τ) (sumAt τ) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "z") nat'⟩,
      ⟨[], [], declaresAt τ (constant "s") (PiAt τ nat' (constant "nat"))⟩,
      ⟨[], [], declaresAt τ (constant "plus") (PiAt τ nat' (PiAt τ (constant "nat") (constant "nat")))⟩,
      ⟨[], [], declaresAt τ (constant "vec") (PiAt τ nat' (sortAt τ (typeAt τ)))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used z) (forall_cons (constant_used s) (forall_cons (constant_used plus)
      (forall_cons (constant_used family) forall_none)))))

theorem two_sorted (z : Θ.constType "z" = some nat) (s : Θ.constType "s" = some (.pi nat nat))
    (family : Θ.constType "vec" = some (.pi nat (.srt .type))) :
    Answered C Θ ⟨[], [], sorted (twoAt noSorts) (twoAt noSorts) type⟩ :=
  kernel! answer (C := C) (Θ := Θ) (question% "Two") plain
    (kernel! (nat', con "z", con "s", con "vec", ()))
    (fun τ => sortedAt τ (twoAt τ) (twoAt τ) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "z") nat'⟩,
      ⟨[], [], declaresAt τ (constant "s") (PiAt τ nat' (constant "nat"))⟩,
      ⟨[], [], declaresAt τ (constant "vec") (PiAt τ nat' (sortAt τ (typeAt τ)))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used z) (forall_cons (constant_used s) (forall_cons (constant_used family) forall_none)))

/-- The variables of the rules on the page: `e` is the first argument of the sum, before it is computed. -/
abbrev y₁ : T (names (V := Empty)) [expr, expr] expr := .var .zero
abbrev e₁ : T (names (V := Empty)) [expr, expr] expr := .var (.succ .zero)
abbrev y₂ : T (names (V := Empty)) [expr, expr, expr] expr := .var .zero
abbrev x₂ : T (names (V := Empty)) [expr, expr, expr] expr := .var (.succ .zero)
abbrev e₂ : T (names (V := Empty)) [expr, expr, expr] expr := .var (.succ (.succ .zero))

/-- `e + y` is replaced by `y` where `e` has been computed to `z`. -/
theorem first_used (rule : Θ.rule ⟨Vectors.plus zero (.var 0), .var 0⟩) : Answered C Θ
    ⟨[expr, expr], [head e₁ (constant "z")], fires (App (App (constant "plus") e₁) y₁) y₁⟩ :=
  used (.rewrite (premises := [head e₁ (constant "z")]) rule _ (fun _ => y₁)
    (fun _ mem => List.mem_singleton.mp mem ▸ (show claimed _ = true by kernel_rfl))
    (kernel! Follows.app (.app (.refl (constant "plus")) (.head (follows_assumed (Θ := .empty)
      (List.mem_singleton.mpr (rfl : head e₁ (constant "z") = head e₁ (constant "z")))))) (.refl y₁)) (.refl y₁))
    (forall_cons (assumed (List.mem_singleton.mpr rfl)) forall_none)

/-- `e + y` is replaced by `s (x + y)` where `e` has been computed to `s x`. -/
theorem second_used (rule : Θ.rule ⟨Vectors.plus (succ (.var 1)) (.var 0), succ (Vectors.plus (.var 1) (.var 0))⟩) :
    Answered C Θ ⟨[expr, expr, expr], [head e₂ (App (constant "s") x₂)],
      fires (App (App (constant "plus") e₂) y₂) (App (constant "s") (App (App (constant "plus") x₂) y₂))⟩ :=
  used (.rewrite (premises := [head e₂ (App (constant "s") x₂)]) rule _ (fun | 0 => y₂ | _ => x₂)
    (fun _ mem => List.mem_singleton.mp mem ▸ (show claimed _ = true by kernel_rfl))
    (kernel! Follows.app (.app (.refl (constant "plus")) (.head (follows_assumed (Θ := .empty)
      (List.mem_singleton.mpr (rfl : head e₂ (App (constant "s") x₂) = head e₂ (App (constant "s") x₂))))))
        (.refl y₂)) (kernel! Follows.refl (Θ := .empty) (hs := [head e₂ (App (constant "s") x₂)])
          (App (constant "s") (App (App (constant "plus") x₂) y₂))))
    (forall_cons (assumed (List.mem_singleton.mpr rfl)) forall_none)

/-- `v` has the length `s (s z)`: both rules are used. -/
theorem proof_accepted (v : Θ.constType "v" = some (vec (Vectors.plus (succ zero) (succ zero))))
    (rules : ∀ r ∈ additions, Θ.rule r) (type : Answered C Θ ⟨[], [], sorted (twoAt noSorts) (twoAt noSorts) type⟩) :
    AcceptedTerm C Θ (vec (succ (succ zero))) (.full (.con "v")) (.con "v") :=
  term_written (.app .con (.app .con (.app .con .con))) .con (kernel! answer (C := C) (Θ := Θ)
    (question% "Computed") plain
    (kernel! (con "z", con "s", con "plus", con "vec", con "v", ()))
    (fun τ => checksAt τ (constant "v") (twoAt τ) (constant "v"))
    (fun τ => [⟨[], [], declaresAt τ (constant "v") (sumAt τ)⟩,
      ⟨[expr, expr], [headAt τ e₁ (constant "z")], firesAt τ (plusAt τ e₁ y₁) y₁⟩,
      ⟨[expr, expr, expr], [headAt τ e₂ (succAt τ x₂)], firesAt τ (plusAt τ e₂ y₂) (succAt τ (plusAt τ x₂ y₂))⟩,
      ⟨[], [], sortedAt τ (twoAt τ) (twoAt τ) (typeAt τ)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used v) (forall_cons (first_used (rules _ List.mem_cons_self))
      (forall_cons (second_used (rules _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (forall_cons type forall_none)))))

/-- The page accepts what the file declares before its theorem. -/
theorem begun : ∃ Θ₀ I, Accepts C (file.tail.map Entry.written) file.tail signature Θ₀ I := by
  have e := Accepts.constant (C := C) .start (Accepts.new (C := C) .start (by decide)) (c := "nat") type_accepted
  have e := e.constant (c := "z") (e.new (by decide)) (known_accepted (c := "nat") rfl)
  have e := e.constant (c := "s") (e.new (by decide)) (function_accepted (c := "nat") rfl)
  have e := e.constant (c := "plus") (e.new (by decide)) (operation_accepted (c := "nat") rfl)
  have e := e.rules additions
  have e := e.constant (c := "vec") (e.new (by decide)) (family_accepted (c := "nat") rfl)
  exact ⟨_, _, e.constant (c := "v") (e.new (by decide)) (sum_accepted rfl rfl rfl rfl)⟩

/-- **The page accepts the file.** -/
theorem accepted : ∃ Θ Θ₀ I, Accepts C (file.map Entry.written) file Θ Θ₀ I := by
  obtain ⟨_, _, e⟩ := begun (C := C)
  have type := two_sorted (C := C) (Θ := signature) rfl rfl rfl
  exact ⟨_, _, _, e.statement (c := "w") (e.new (by decide))
    (type_written (.app .con (.app .con (.app .con .con))) .type (kernel! type))
    (proof_accepted rfl (fun _ mem => .inr mem) type)⟩

theorem rules_covered (r : RewriteRule) (member : signature.rule r) : r ∈ additions := member.elim False.elim id

theorem nothing_defined (c : String) : signature.body c = none := by
  simp only [signature, declare, addRules, Theory.empty, ite_self]

/-- **Nothing that the file may tell makes the page accept `v` at the length `s z`.** -/
theorem not_accepted (t : T (names (V := Empty)) [] expr) :
    ¬ Answered C signature ⟨[], [], checks t (expression [] (vec (succ zero))) (expression [] (.con "v"))⟩ := by
  intro answered
  obtain ⟨_, _, accepts⟩ := begun (C := C)
  have rests := accepts.rests
  obtain ⟨_, found, same⟩ := Dedukti.HasType.con_inv (typed_of_file (C := C) (told := Tells signature) (Δ := [])
    (hs := []) (t := t) rests.bodies rests.types (fun _ _ => id) hasContext_nil trivial (u := .con "v")
    (A := vec (succ zero)) .con (.app .con (.app .con .con)) (kernel! answered))
  obtain rfl : vec (plus (succ zero) (succ zero)) = _ := Option.some.inj found
  have second := Conv.rule (theory := signature) (.inr (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun | 0 => succ zero | _ => zero)
  have first := Conv.rule (theory := signature) (.inr List.mem_cons_self) (fun _ => succ zero)
  have two : Conv signature (vec (plus (succ zero) (succ zero))) (vec (succ (succ zero))) :=
    Conv.app (.refl _) (.trans _ _ _ second (Conv.app (.refl _) first))
  let cover : signature.Cover := ⟨fun _ => true, additions, fun c _ => nothing_defined c, rules_covered⟩
  exact not_conv_of_normal (confluent_of_orthogonal (orthogonal_of_check additions rules_covered nothing_defined
      (by decide))) (normal_of_normalTest cover (vec (succ (succ zero))) (by decide))
    (normal_of_normalTest cover (vec (succ zero)) (by decide)) (by decide) (.trans _ _ _ (.symm _ _ two) same)
end
end Vectors

end Mettapedia.Validation.Dedukti.KernelPage
