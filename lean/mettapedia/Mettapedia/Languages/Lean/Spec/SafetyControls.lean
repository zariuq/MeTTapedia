module

public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.Lean.Spec.CheckDeclControls

/-!
# Controls for the safe fragment

Beside a recursive definition `f`, Lean declares `f._unsafe_rec`, a `partial` definition that
calls itself, for compiled code; the kernel receives it as a block of mutual definitions, whose
values it checks with the block declared. When `f` is itself `partial`, `f` is an opaque constant,
which safe declarations use.

Positive controls: under a policy that allows `partial` and `unsafe` declarations, `Nat`, the
block of one `loop._unsafe_rec : Nat := loop._unsafe_rec`, the opaque `loop : Nat := Nat.zero`
and the safe `useLoop : Nat := Nat.succ loop` are checked and admitted (`loop_admitted`). The
`partial` definition `useRec : Nat := Nat.succ loop._unsafe_rec`, which does not call itself, is
admitted as a block of one (`partial_use_admitted`), as Lean's kernel admits it in a block; an
`unsafe` definition may use `loop._unsafe_rec` too (`unsafe_use_checked`), and an `unsafe`
definition that calls itself is admitted alone and as a block of one (`unsafe_loop_checked`). In
a `partial` declaration `loop._unsafe_rec` is typed (`unsafeRec_typed_partial`).

Negative controls: received alone, `useRec` is refused, its value checked at `safe`
(`partial_use_alone_refused`), as Lean's kernel refuses it; so is `loop._unsafe_rec`, its value
checked before it is declared (`recursive_alone_refused`). A safe definition using
`loop._unsafe_rec` is refused (`safe_use_refused`), and so are a `partial` definition using an
`unsafe` one (`unsafe_in_partial_refused`) and the block under the default policy
(`partial_policy_refused`). In the specification `loop._unsafe_rec` is typed in no safe
declaration, over any context whose `let` values keep to the safe constants, because the admitted
environment has a closed safe part (`unsafeRec_untyped_safe`); nor is the value of `useRec`
(`useRec_untyped_safe`), as a definition received alone would need.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Block Check CheckDeclControls

namespace SafetyControls

def unsafeRecName : Name := `loop._unsafe_rec
def loopName : Name := `loop

def unsafeRecT : Expr := .const unsafeRecName []
def loopT : Expr := .const loopName []

/-- The value of `useRec : Nat := Nat.succ loop._unsafe_rec`. -/
def useRecV : Expr := succT unsafeRecT

/-- `partial` and `unsafe` declarations allowed. -/
def lenient : AxiomPolicy := { allowUnsafe := true, allowPartial := true }

/-- `Nat`; the block of one `loop._unsafe_rec : Nat := loop._unsafe_rec`, `partial`; the opaque
`loop : Nat := Nat.zero` that safe declarations use; and a safe definition using it. -/
def loopPrelude : List Decl :=
  [.inductDecl false natDecl,
   .mutualDecl 0 .partial [(unsafeRecName, natT, unsafeRecT)],
   .opaqueDecl loopName 0 natT zeroT false,
   .defnDecl `useLoop 0 natT (succT loopT) .safe]

/-! ## Positive controls -/

theorem loop_checked (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false [] loopPrelude = true := by
  cases pg <;> decide +kernel

theorem loop_admitted (pg : ProjGuardPolicy) :
    TypedEnvExt true pg lenient (envOf [] false, fun _ => False)
      (Decl.envs loopPrelude (envOf [] false, fun _ => False)) :=
  checkDecls_sound (fun _ h => by cases h) (loop_checked pg)

theorem partial_use_checked (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      (loopPrelude ++ [.mutualDecl 0 .partial [(`useRec, natT, useRecV)]]) = true := by
  cases pg <;> decide +kernel

theorem partial_use_admitted (pg : ProjGuardPolicy) :
    TypedEnvExt true pg lenient (envOf [] false, fun _ => False)
      (Decl.envs (loopPrelude ++ [.mutualDecl 0 .partial [(`useRec, natT, useRecV)]])
        (envOf [] false, fun _ => False)) :=
  checkDecls_sound (fun _ h => by cases h) (partial_use_checked pg)

theorem unsafe_use_checked (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      (loopPrelude ++ [.defnDecl `useRec 0 natT useRecV .unsafe]) = true := by
  cases pg <;> decide +kernel

theorem unsafe_loop_checked (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      [.inductDecl false natDecl, .defnDecl `uloop 0 natT (.const `uloop []) .unsafe,
       .mutualDecl 0 .unsafe [(`uloop2, natT, .const `uloop2 [])]] = true := by
  cases pg <;> decide +kernel

/-- The environment and equations `loopPrelude` builds. -/
def loopSt : Env × (Equation → Prop) := Decl.envs loopPrelude (envOf [] false, fun _ => False)

theorem loopSt_unsafeRec :
    loopSt.1.lookup unsafeRecName =
      some (.defnInfo unsafeRecName 0 natT unsafeRecT .partial) := by
  simp [loopSt, loopPrelude, Decl.envs, Decl.env, mutualRecords, Env.extend, ConstInfo.name,
    unsafeRecName, loopName]

theorem unsafeRec_typed_partial (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg loopSt.1 loopSt.2 0 .partial Γ unsafeRecT natT :=
  .constDF (ls := []) (ls' := []) loopSt_unsafeRec ⟨fun h => (by cases h), fun _ h => nomatch h⟩
    (by decide) (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

/-! ## Negative controls -/

theorem partial_use_alone_refused (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      (loopPrelude ++ [.defnDecl `useRec 0 natT useRecV .partial]) = false := by
  cases pg <;> decide +kernel

theorem recursive_alone_refused (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      [.inductDecl false natDecl, .defnDecl unsafeRecName 0 natT unsafeRecT .partial] = false := by
  cases pg <;> decide +kernel

theorem safe_use_refused (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      (loopPrelude ++ [.defnDecl `bad 0 natT useRecV .safe]) = false := by
  cases pg <;> decide +kernel

theorem unsafe_in_partial_refused (pg : ProjGuardPolicy) :
    checkDecls true pg lenient 8 [] false []
      [.inductDecl false natDecl, .defnDecl `uloop 0 natT (.const `uloop []) .unsafe,
       .mutualDecl 0 .partial [(`p, natT, succT (.const `uloop []))]] = false := by
  cases pg <;> decide +kernel

theorem partial_policy_refused (pg : ProjGuardPolicy) :
    checkDecls true pg {} 8 [] false [] (loopPrelude.take 2) = false := by
  cases pg <;> decide +kernel

/-- The admitted environment has a closed safe part. -/
theorem loopSt_safeClosed : SafeClosed loopSt.1 loopSt.2 :=
  (loop_admitted .strictNeverZero).safeClosed (st := (envOf [] false, fun _ => False))
    SafeClosed.empty

/-- **`loop._unsafe_rec` is typed in no safe declaration**, at any universe arguments, in any
context whose `let` values keep to the safe constants. -/
theorem unsafeRec_untyped_safe (ext : Bool) (pg : ProjGuardPolicy) (U : Nat)
    {Γ : List LocalDecl} (hΓ : ∀ d ∈ Γ, d.TermConsts loopSt.1.SafeConst) (ls : List VLevel)
    (A : Expr) : ¬ TypedHasType ext pg loopSt.1 loopSt.2 U .safe Γ (.const unsafeRecName ls) A :=
  fun h => by
    have hc : loopSt.1.SafeConst unsafeRecName :=
      (termConsts_of_typedDefEq loopSt_safeClosed.terms h hΓ).1
    exact (hc.allowed loopSt_unsafeRec).2 rfl rfl

/-- **The value of `useRec` is typed in no safe declaration**: received alone, `useRec` is
refused by the specification as by the checker. -/
theorem useRec_untyped_safe (ext : Bool) (pg : ProjGuardPolicy) (U : Nat)
    {Γ : List LocalDecl} (hΓ : ∀ d ∈ Γ, d.TermConsts loopSt.1.SafeConst) (A : Expr) :
    ¬ TypedHasType ext pg loopSt.1 loopSt.2 U .safe Γ useRecV A :=
  fun h => by
    obtain ⟨-, hc⟩ := (termConsts_of_typedDefEq loopSt_safeClosed.terms h hΓ).1
    exact (hc.allowed loopSt_unsafeRec).2 rfl rfl

end SafetyControls

end Mettapedia.Languages.Lean.Spec
