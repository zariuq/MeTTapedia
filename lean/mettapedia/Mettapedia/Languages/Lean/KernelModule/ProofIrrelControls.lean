module

public import Mettapedia.Languages.Lean.KernelModule.DerivationControls
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
meta import Mettapedia.Languages.Lean.KernelModule.Source

/-!
# Early proof-irrelevance controls in the written kernel

Early proof irrelevance (`irrelOrElse`) runs at most once per comparison
chain, after core steps and before congruence or delta unfolding:

* `Returns.mayBeProof_result` and `Returns.irrelOrElse_result`: every
  derived `e.mayBeProof` and `chk.irrelOrElse` call agrees with the
  specification via `Coverage.source_sound`.
* Syntactic non-proof filter (`Controls.mayBeProof_skip_sort`,
  `Controls.mayBeProof_skip_pi`, `Controls.mayBeProof_skip_nat`,
  `Controls.mayBeProof_keeps_lam_and_str`): `Sort`, `Pi`, and natural
  literals skip straight to `fallback ()` with zero `rec` calls, while
  `lam` and string literals remain `true` so `mayBeProof_false_isProp_ne_ok`
  holds unconditionally.
* Positive controls (`Controls.irrelOrElse_slowTriv_beats_unfold`,
  `Controls.synthStep_deep_no_delta`, `Controls.typedDefEq_slowTriv_trueIntro`,
  `Controls.irrelOrElse_convertible_prop`, `Controls.typedDefEq_alias_trueIntro`):
  proofs of identical or convertible propositions succeed immediately
  without invoking `fallback` or delta unfolding.
* Near-miss #1 (`Controls.irrelOrElse_prop_mismatch_no`,
  `Controls.run_prop_mismatch_no_ge`, `Controls.irrelOrElse_proof_vs_nat_no`,
  `Controls.run_proof_vs_nat_no_ge`): once the left term is established to be
  a proof of a `Prop`, a mismatched right type refuses immediately with `.no`
  without invoking `fallback` or unfolding the left term.
* Near-miss #2 (`Controls.irrelOrElse_props_fallback`,
  `Controls.run_distinct_props_no_ge`, `Controls.irrelOrElse_aliasProp_fallback`,
  `Controls.run_aliasProp_ok`): propositions themselves (`P : Prop : Sort 1`)
  fall back rather than being equated or prematurely refused.
* Near-miss #3 (`Controls.irrelOrElse_nonProp_skips_right`): when the left
  operand is not a proof (`isProp = .no`), `irrelOrElse` enters `fallback`
  without synthesizing the right operand.
* Near-miss #4 (`Controls.irrelOrElse_out_left`,
  `Controls.irrelOrElse_out_isProp`, `Controls.irrelOrElse_out_right`,
  `Controls.irrelOrElse_out_conv`): exhaustion (`.out`) propagates at every
  premise and is never turned into `.no` or `fallback`.
* Source-rule derivations (`Controls.mayBeProof_sort_false`,
  `Controls.mayBeProof_pi_false`, `Controls.mayBeProof_nat_false`,
  `Controls.mayBeProof_lam_true`, `Controls.mayBeProof_str_true`,
  `Controls.irrelOrElse_sort_skips_to_heads`): derived directly from the
  written rows with empty host facts and zero `chk.run` premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Block

namespace Returns

variable {h : Host} {facts : Facts} {k f c g a b w : KVal} {K : Setting}
  {fuel chain : ℕ} {Γ : List LocalDecl}

theorem mayBeProof_result
    (answer : Returns facts "e.mayBeProof" [a] w)
    (host : HostOK (hostRelations h) facts)
    {A : Expr} (term : Read.expr h a = some A) :
    Read.bool w = some (Check.mayBeProof A) := by
  have observed := answer.sound host
  rw [Term.Heads.eMayBeProof (S := specs h) (h := h)] at observed
  exact observed A term

theorem irrelOrElse_result
    (answer : Returns facts "chk.irrelOrElse" [k,f,c,g,a,b] w)
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some K) (depth : Read.num f = some fuel)
    (bound : Read.num c = some chain) (context : Read.ctx h g = some Γ)
    {A B : Expr} (left : Read.expr h a = some A) (right : Read.expr h b = some B) :
    Read.res (Read.expr h) w = some
      (irrelOrElse K.U (Conv.runK K fuel) Γ A B fun _ =>
        Step.synthHeads K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K fuel)
          (Step.tailAtK K fuel chain) Γ A B) := by
  have observed := answer.sound host
  rw [Eta.Heads.chkIrrelOrElse (S := specs h) (h := h) (F := formers h)] at observed
  exact observed K fuel chain Γ A B setting depth bound context left right

end Returns

namespace Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Small environment with `Nat`, `True`, convertible alias `AliasTrue := True`,
distinct propositions `P` and `Q`, multi-step definitions `deep0..deep4` and
`slowTriv`, and a non-Prop constant function `dropArg`. -/
def irrelEnv : Env :=
  Env.ofInfos (blockInfos natDecl false ++
    [ .inductInfo `True 0 (.sort .zero) 0 0 0 [`True] [`True.intro] false false false,
      .ctorInfo `True.intro 0 (.const `True []) `True 0 0 0 false,
      .defnInfo `AliasTrue 0 (.sort .zero) (.const `True []) .safe,
      .axiomInfo `hAlias 0 (.const `AliasTrue []) false,
      .axiomInfo `P 0 (.sort .zero) false,
      .axiomInfo `Q 0 (.sort .zero) false,
      .axiomInfo `hP 0 (.const `P []) false,
      .axiomInfo `hQ 0 (.const `Q []) false,
      .defnInfo `slowP 0 (.const `P []) (.const `hP []) .safe,
      .defnInfo `deep0 0 (.const `True []) (.const `True.intro []) .safe,
      .defnInfo `deep1 0 (.const `True []) (.const `deep0 []) .safe,
      .defnInfo `deep2 0 (.const `True []) (.const `deep1 []) .safe,
      .defnInfo `deep3 0 (.const `True []) (.const `deep2 []) .safe,
      .defnInfo `deep4 0 (.const `True []) (.const `deep3 []) .safe,
      .axiomInfo `n0 0 (.const `Nat []) false,
      .defnInfo `slowTriv 0 (.forallE (.const `Nat []) (.const `True []))
        (.lam (.const `Nat []) (.const `deep4 [])) .safe,
      .defnInfo `dropArg 0 (.forallE (.const `Nat []) (.const `Nat []))
        (.lam (.const `Nat []) (.const `Nat.zero [])) .safe ])

def slowTrivApp : Expr := .app (.const `slowTriv []) (.const `n0 [])
def dropArgApp : Expr := .app (.const `dropArg []) (.const `n0 [])

/-! ### Syntactic non-proof filter -/

theorem mayBeProof_skip_sort (U : Nat) (Γ : List LocalDecl) (l : Lean4Lean.VLevel) (h' : Expr)
    (fb : Unit → Res Expr) :
    irrelOrElse U (fun _ => .out) Γ (.sort l) h' fb = fb () := rfl

theorem mayBeProof_skip_pi (U : Nat) (Γ : List LocalDecl) (A B h' : Expr)
    (fb : Unit → Res Expr) :
    irrelOrElse U (fun _ => .out) Γ (.forallE A B) h' fb = fb () := rfl

theorem mayBeProof_skip_nat (U : Nat) (Γ : List LocalDecl) (n : Nat) (h' : Expr)
    (fb : Unit → Res Expr) :
    irrelOrElse U (fun _ => .out) Γ (.lit (.natVal n)) h' fb = fb () := rfl

theorem mayBeProof_keeps_lam_and_str (A b : Expr) (s : String) :
    mayBeProof (.lam A b) = true ∧ mayBeProof (.lit (.strVal s)) = true :=
  ⟨rfl, rfl⟩

/-! ### Positive controls -/

/-- Positive control 1: `slowTriv n0 ≡ True.intro` succeeds in `irrelOrElse`
with `fallback := fun _ => .out`, proving unfolding is never invoked. -/
theorem irrelOrElse_slowTriv_beats_unfold :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 4) []
      slowTrivApp (.const `True.intro []) (fun _ => .out) = .ok (.const `True []) := rfl

/-- Positive control 1 (zero chain budget): `deep4 ≡ True.intro` succeeds in
`synthStep` even when `tail := fun _ _ => .out` forbids any delta step. -/
theorem synthStep_deep_no_delta :
    synthStep true .strictNeverZero irrelEnv [] [] 0 .safe
      (run true .strictNeverZero irrelEnv [] [] 0 .safe 4) (fun _ _ => .out) []
      (.const `deep4 []) (.const `True.intro []) = .ok (.const `True []) := rfl

/-- Soundness witness for `slowTriv n0 ≡ True.intro : True`. -/
theorem typedDefEq_slowTriv_trueIntro :
    TypedDefEq true .strictNeverZero irrelEnv (fun _ => False) 0 .safe []
      slowTrivApp (.const `True.intro []) (.const `True []) :=
  run_sound (eqL := []) (arithL := []) (fun _ h => nomatch h) (fun _ h => nomatch h) 5
    (.synth [] slowTrivApp (.const `True.intro [])) (.const `True []) rfl

/-- Positive control 2: convertible propositions (`AliasTrue := True`) equate
their proofs without invoking `fallback`. -/
theorem irrelOrElse_convertible_prop :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 6) []
      (.const `hAlias []) (.const `True.intro []) (fun _ => .out) =
      .ok (.const `AliasTrue []) := rfl

/-- Soundness witness for `hAlias ≡ True.intro : AliasTrue`. -/
theorem typedDefEq_alias_trueIntro :
    TypedDefEq true .strictNeverZero irrelEnv (fun _ => False) 0 .safe []
      (.const `hAlias []) (.const `True.intro []) (.const `AliasTrue []) :=
  run_sound (eqL := []) (arithL := []) (fun _ h => nomatch h) (fun _ h => nomatch h) 7
    (.synth [] (.const `hAlias []) (.const `True.intro [])) (.const `AliasTrue []) rfl

/-! ### Near-miss #1: early Prop-mismatch refusal -/

/-- Distinct `Prop`s (`slowP : P` vs `hQ : Q`) refuse immediately with `.no`
in `irrelOrElse` without invoking `fallback` or unfolding `slowP`. -/
theorem irrelOrElse_prop_mismatch_no :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 6) []
      (.const `slowP []) (.const `hQ []) (fun _ => .out) = .no := rfl

theorem run_prop_mismatch_no :
    run true .strictNeverZero irrelEnv [] [] 0 .safe 7
      (.synth [] (.const `slowP []) (.const `hQ [])) = .no := rfl

theorem run_prop_mismatch_no_ge {f : Nat} (hf : 7 ≤ f) :
    run true .strictNeverZero irrelEnv [] [] 0 .safe f
      (.synth [] (.const `slowP []) (.const `hQ [])) = .no :=
  run_no_mono hf run_prop_mismatch_no

/-- Proof vs natural literal (`deep4 : True` vs `0 : Nat`) refuses immediately
without unfolding `deep4` because `mayBeProof` guards only the left operand. -/
theorem irrelOrElse_proof_vs_nat_no :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 6) []
      (.const `deep4 []) (.lit (.natVal 0)) (fun _ => .out) = .no := rfl

theorem run_proof_vs_nat_no :
    run true .strictNeverZero irrelEnv [] [] 0 .safe 7
      (.synth [] (.const `deep4 []) (.lit (.natVal 0))) = .no := rfl

theorem run_proof_vs_nat_no_ge {f : Nat} (hf : 7 ≤ f) :
    run true .strictNeverZero irrelEnv [] [] 0 .safe f
      (.synth [] (.const `deep4 []) (.lit (.natVal 0))) = .no :=
  run_no_mono hf run_proof_vs_nat_no

/-! ### Near-miss #2: propositions themselves (`P : Prop : Sort 1`) -/

/-- Distinct propositions `P` and `Q` are NOT proofs (`P : Prop : Sort 1`), so
`irrelOrElse` invokes `fallback ()`. -/
theorem irrelOrElse_props_fallback :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 6) []
      (.const `P []) (.const `Q []) (fun _ => .ok (.const `Nat [])) =
      .ok (.const `Nat []) := rfl

theorem run_distinct_props_no :
    run true .strictNeverZero irrelEnv [] [] 0 .safe 7
      (.synth [] (.const `P []) (.const `Q [])) = .no := rfl

theorem run_distinct_props_no_ge {f : Nat} (hf : 7 ≤ f) :
    run true .strictNeverZero irrelEnv [] [] 0 .safe f
      (.synth [] (.const `P []) (.const `Q [])) = .no :=
  run_no_mono hf run_distinct_props_no

/-- Convertible propositions `AliasTrue` and `True` fall through `irrelOrElse`
and succeed via delta unfolding. -/
theorem irrelOrElse_aliasProp_fallback :
    irrelOrElse 0 (run true .strictNeverZero irrelEnv [] [] 0 .safe 6) []
      (.const `AliasTrue []) (.const `True []) (fun _ => .ok (.const `Nat [])) =
      .ok (.const `Nat []) := rfl

theorem run_aliasProp_ok :
    run true .strictNeverZero irrelEnv [] [] 0 .safe 8
      (.synth [] (.const `AliasTrue []) (.const `True [])) = .ok (.sort .zero) := rfl

/-! ### Near-miss #3: non-Prop left operand never synthesizes right operand -/

/-- When `h` has type `Nat : Sort 1`, `irrelOrElse` enters `fallback ()`
without calling `rec (.synth Γ h' h')` (even when `rec` returns `.out` on `h'`). -/
theorem irrelOrElse_nonProp_skips_right (h' sentinel : Expr) :
    let recF : Task → Res Expr := fun t =>
      match t with
      | .synth [] e₁ e₂ =>
        if e₁.eqB dropArgApp && e₂.eqB dropArgApp then .ok (.const `Nat [])
        else if e₁.eqB (.const `Nat []) && e₂.eqB (.const `Nat []) then .ok (.sort (.succ .zero))
        else .out
      | _ => .out
    irrelOrElse 0 recF [] dropArgApp h' (fun _ => .ok sentinel) = .ok sentinel := rfl

/-! ### Near-miss #4: exhaustion honesty (`.out` propagates at every premise) -/

theorem irrelOrElse_out_left {U : Nat} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {h h' : Expr} {fb : Unit → Res Expr}
    (hm : mayBeProof h = true) (h₁ : rec (.synth Γ h h) = .out) :
    irrelOrElse U rec Γ h h' fb = .out := by
  simp [irrelOrElse, hm, h₁, Res.bindElse]

theorem irrelOrElse_out_isProp {U : Nat} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {h h' p : Expr} {fb : Unit → Res Expr}
    (hm : mayBeProof h = true) (h₁ : rec (.synth Γ h h) = .ok p)
    (h₂ : isProp U rec Γ p = .out) :
    irrelOrElse U rec Γ h h' fb = .out := by
  simp [irrelOrElse, hm, h₁, h₂, Res.bindElse]

theorem irrelOrElse_out_right {U : Nat} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {h h' p : Expr} {fb : Unit → Res Expr}
    (hm : mayBeProof h = true) (h₁ : rec (.synth Γ h h) = .ok p)
    (h₂ : isProp U rec Γ p = .ok ()) (h₃ : rec (.synth Γ h' h') = .out) :
    irrelOrElse U rec Γ h h' fb = .out := by
  simp [irrelOrElse, hm, h₁, h₂, h₃, Res.bindElse, Res.bind]

theorem irrelOrElse_out_conv {U : Nat} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {h h' p p' : Expr} {fb : Unit → Res Expr}
    (hm : mayBeProof h = true) (h₁ : rec (.synth Γ h h) = .ok p)
    (h₂ : isProp U rec Γ p = .ok ()) (h₃ : rec (.synth Γ h' h') = .ok p')
    (h₄ : conv rec Γ p' p = .out) :
    irrelOrElse U rec Γ h h' fb = .out := by
  simp [irrelOrElse, hm, h₁, h₂, h₃, h₄, Res.bindElse, Res.bind, Res.map]

/-! ### Direct source-rule derivations (empty host facts, zero `chk.run` premises) -/

theorem mayBeProof_sort_false (l : T) :
    Der (mkApp "e.mayBeProof" [mkApp "e.sort" [l]]) (atom "bool.f") := by
  use_kernel_row "E-MAYBEPROOF-SORT" [l]
    ⟨mkApp "e.mayBeProof" [mkApp "e.sort" [.var 0]], [], atom "bool.f"⟩

theorem mayBeProof_pi_false (a b : T) :
    Der (mkApp "e.mayBeProof" [mkApp "e.pi" [a, b]]) (atom "bool.f") := by
  use_kernel_row "E-MAYBEPROOF-PI" [a, b]
    ⟨mkApp "e.mayBeProof" [mkApp "e.pi" [.var 0, .var 1]], [], atom "bool.f"⟩

theorem mayBeProof_nat_false (n : T) :
    Der (mkApp "e.mayBeProof" [mkApp "e.nat" [n]]) (atom "bool.f") := by
  use_kernel_row "E-MAYBEPROOF-NAT" [n]
    ⟨mkApp "e.mayBeProof" [mkApp "e.nat" [.var 0]], [], atom "bool.f"⟩

theorem mayBeProof_lam_true (a b : T) :
    Der (mkApp "e.mayBeProof" [mkApp "e.lam" [a, b]]) (atom "bool.t") := by
  use_kernel_row "E-MAYBEPROOF-LAM" [a, b]
    ⟨mkApp "e.mayBeProof" [mkApp "e.lam" [.var 0, .var 1]], [], atom "bool.t"⟩

theorem mayBeProof_str_true (s : T) :
    Der (mkApp "e.mayBeProof" [mkApp "e.str" [s]]) (atom "bool.t") := by
  use_kernel_row "E-MAYBEPROOF-STR" [s]
    ⟨mkApp "e.mayBeProof" [mkApp "e.str" [.var 0]], [], atom "bool.t"⟩

/-- On a `Sort` left operand, `chk.irrelOrElse` skips straight to
`thunk.force(th.ss.heads ...)` via `IRRELORELSE` + `E-MAYBEPROOF-SORT` +
`IRRELORELSE-1-F` with zero `chk.run` premises and empty host facts. -/
theorem irrelOrElse_sort_skips_to_heads (k f c g l b r : T)
    (hfb : Der (mkApp "thunk.force" [mkApp "th.ss.heads" [k, f, c, g, mkApp "e.sort" [l], b]]) r) :
    Der (mkApp "chk.irrelOrElse" [k, f, c, g, mkApp "e.sort" [l], b]) r := by
  use_kernel_row "IRRELORELSE" [k, f, c, g, mkApp "e.sort" [l], b, atom "bool.f", r]
    ⟨mkApp "chk.irrelOrElse" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5],
      [.call (mkApp "e.mayBeProof" [.var 4]) (.var 6),
       .call (mkApp "chk.irrelOrElse.1" [.var 6, .var 0, .var 1, .var 2, .var 3, .var 4, .var 5])
         (.var 7)],
      .var 7⟩
  refine ⟨mayBeProof_sort_false l, ?_⟩
  use_kernel_row "IRRELORELSE-1-F" [k, f, c, g, mkApp "e.sort" [l], b, r]
    ⟨mkApp "chk.irrelOrElse.1" [atom "bool.f", .var 0, .var 1, .var 2, .var 3, .var 4, .var 5],
      [.call (mkApp "thunk.force" [mkApp "th.ss.heads" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5]])
         (.var 6)],
      .var 6⟩
  exact hfb

end Controls

#print axioms mayBeProof_false_isProp_ne_ok
#print axioms irrelOrElse_sound
#print axioms irrelOrElse_le
#print axioms synthStepAt_sound
#print axioms synthStepAt_le
#print axioms run_sound
#print axioms run_mono
#print axioms run_no_mono
#print axioms run_diag_eq
#print axioms Returns.mayBeProof_result
#print axioms Returns.irrelOrElse_result
#print axioms Controls.irrelOrElse_slowTriv_beats_unfold
#print axioms Controls.synthStep_deep_no_delta
#print axioms Controls.typedDefEq_slowTriv_trueIntro
#print axioms Controls.irrelOrElse_convertible_prop
#print axioms Controls.typedDefEq_alias_trueIntro
#print axioms Controls.irrelOrElse_prop_mismatch_no
#print axioms Controls.run_prop_mismatch_no_ge
#print axioms Controls.irrelOrElse_proof_vs_nat_no
#print axioms Controls.run_proof_vs_nat_no_ge
#print axioms Controls.irrelOrElse_props_fallback
#print axioms Controls.run_distinct_props_no_ge
#print axioms Controls.run_aliasProp_ok
#print axioms Controls.irrelOrElse_nonProp_skips_right
#print axioms Controls.irrelOrElse_out_left
#print axioms Controls.irrelOrElse_out_isProp
#print axioms Controls.irrelOrElse_out_right
#print axioms Controls.irrelOrElse_out_conv
#print axioms Controls.irrelOrElse_sort_skips_to_heads

end Mettapedia.Languages.Lean.KernelModule
