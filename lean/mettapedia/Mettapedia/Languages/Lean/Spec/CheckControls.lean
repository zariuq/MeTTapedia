module

public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.VecControls
public import Mettapedia.Languages.Lean.Spec.BlockCheckControls

/-!
# Controls for the typed conversion checker

Positive controls: the checker admits a judgment that needs each of its steps, decided by the
kernel under both projection policies, and the judgment holds in the specification
(`check_sound`):

* delta: `x : T ⊢ Nat.succ x : Nat` where `T := Nat` (`delta_typed`), which inference refuses
  (`delta_not_inferred`);
* beta in a type: `x : (fun α => α) Nat ⊢ Nat.succ x : Nat` (`beta_typed`);
* rewriting by an equation: `Nat.rec` applied to `Nat.succ Nat.zero` reduces by its computation
  rules (`iota_typed`);
* a literal against its constructor form: `2 ≡ Nat.succ (Nat.succ Nat.zero) : Nat`
  (`lit_typed`);
* levels compared by the decision procedure: `Sort (max u u) ≡ Sort u` (`sort_max_typed`);
* function eta: `fun x => f x ≡ f` (`eta_typed`);
* proof irrelevance: two proofs of one proposition (`irrel_typed`);
* projections: `p : Pt ⊢ p.0 : Bool` (`proj_typed`), the fields of `h : P ∧ Q` at the
  propositions `P` and `Q` (`and_proj_typed`), a projection of a constructor application
  (`projBeta_typed`), and structure eta `p ≡ Pt.mk p.0` (`structEta_typed`);
* major premises: a literal (`iota_lit_typed`), a proof of `a = a` that `K` replaces by
  `Eq.refl a` (`k_typed`), an index that converts to the rule's (`k_index_typed`), and a variable
  of a structure expanded by eta (`pt_rec_eta_typed`);
* the projection policy: the field of `Wrap.{u} α : Sort u`, an admitted structure
  (`admit_wrap`), projects under the kernel's policy (`wrap_proj_typed`);
* arithmetic: `Nat.add` defined by `Nat.rec`, admitted from the empty environment
  (`addEnv_admitted`), is admitted to arithmetic, the checker deciding its defining equations
  (`add_admitted`), which gives its literal family (`add_family`). Then `Nat.add 2 3 ≡ 5` at fuel 3
  (`add_lit_typed`), for which the checker without the step has no answer at fuel 8, its search
  ending with the fuel (`add_lit_unary_refused`); `Nat.add (2 ^ 64) (2 ^ 64) ≡ 2 ^ 65` at fuel 3
  (`add_big_typed`); and
  `Nat.add (Nat.add 1 1) 3 ≡ 5`, the argument reduced first (`add_nested_typed`). In an
  argument, `Nat.succ` of a literal and `Nat.zero` read as literals, as the kernel reads them:
  `Nat.add (Nat.succ (2 ^ 64)) (2 ^ 64) ≡ 2 ^ 65 + 1` at fuel 6 (`add_numeral_typed`). With
  `Nat`, `Bool` and every operation defined by `Nat.rec` (`opsEnv`, closed: `opsEnv_closed`),
  every operation is admitted (`ops_admitted`), so each family of claims is met by a definition,
  and `2 ^ 100`, `3 - 5`, `1 <<< 64`, `7 == 7` and `7 ≤ 3` compute at fuel 3 (`ops_typed`).

Negative controls, for every fuel: `Bool.true` and `Bool.false` are never compared equal
(`true_false_refused`), nor `Sort 0` and `Sort 1` (`sort_zero_one_refused`); an opaque constant
and an axiom never unfold (`opaque_refused`, `axiom_refused`); without the extensions a projection
is never typed (`proj_refused_without_ext`); `Bool`, with two constructors, has no projection
(`bool_proj_refused`) and no structure eta (`bool_structEta_refused`). At the fuel of the
positive controls, a field of type `Nat` of a structure in `Prop` is not projected
(`pbox_proj_refused`), where the fields of `And` are (`and_proj_typed`); a computation rule does
not fire on a variable of type `Nat` (`iota_stuck_refused`) nor `K` on a proof of `a = b`
(`k_refused`); and under the strict policy the field of `Wrap` does not project
(`wrap_proj_strict_refused`). Each of these four is refused with fuel to spare, so at every larger
fuel (`pbox_proj_refused_ge`, `iota_stuck_refused_ge`, `k_refused_ge`,
`wrap_proj_strict_refused_ge`, by `Check.run_no_mono`).

Negative controls of arithmetic: outside an operation's argument a successor of a literal takes no
step (`succ_lit_no_step`); the arithmetic step never fires on a variable (`arithJ_var`, and
`Check.arithJ_eq_some` in general), and `x : Nat ⊢ Nat.add x 3 ≢ 3` at the fuel of the positive
controls (`add_var_refused`), with fuel to spare, so at every larger fuel (`add_var_refused_ge`). A
wrong `Nat.add := fun x y => x`, admitted as a definition (`badAddEnv_admitted`), is not admitted to
arithmetic (`badAdd_not_admitted`): its second equation, which reads `x ≡ Nat.succ x`, is refused
(`badAdd_succ_refused`), and with the operations it admits the checker refuses `Nat.add 2 3 ≡ 5`
(`badAdd_lit_refused`), while it checks what the definition computes, `Nat.add 2 3 ≡ 2`
(`badAdd_lit_typed`); all at the fuel of the positive control.

Negative controls of the block check, for every fuel: a field above the block's level
(`big_refused`), a negative occurrence read as a non-recursive or as a recursive field
(`neg_refused`, `neg_rec_refused`), and constructors without their type former in scope
(`bool_without_former_refused`) are refused; and no block that passes the check installs the
forged record of `Bool` from the empty environment (`checked_not_forged`). Under that record the
checker, like the specification, compares `Bool.true` with `Bool.false`
(`forged_true_false_checked`), which is why the refusal belongs to admission.

Acceptance: the block `Vec` over the signature `vecSig`, which the block check by inference
refuses (`VecControls.vec_checkB_refused`), passes the check by the checker (`vec_checked`) and
is admitted from it (`admit_vec_checked`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.CheckControls

open Lean4Lean Block Check VecControls
open NatLitArith (NatOp litE app2)

/-! ## Terms -/

/-- `Nat`. -/
def tNat : Expr := .const natName []
/-- `Nat.zero`. -/
def tZ : Expr := .const natZeroName []
/-- `Nat.succ e`. -/
def tS (e : Expr) : Expr := .app (.const natSuccName []) e

/-- `fun _ : Nat => Nat`, a motive into `Type`. -/
def motive : Expr := .lam tNat tNat
/-- `fun n (ih : motive n) => Nat.succ ih`. -/
def succMinor : Expr := .lam tNat (.lam (.app motive (.bvar 0)) (tS (.bvar 0)))
/-- `Nat.rec.{1} motive Nat.zero succMinor t`. -/
def recApp (t : Expr) : Expr :=
  ((((Expr.const (recName natName) [.succ .zero]).app motive).app tZ).app succMinor).app t

/-! ## Environments -/

/-- `Nat` with the definition `T : Type := Nat`. -/
def tEnv : Env :=
  (blockInfos natDecl false ++ [ConstInfo.defnInfo `T 0 (.sort (.succ .zero)) tNat .safe]).foldl
    Env.extend Env.empty

/-- `Nat` with the axiom `ax : Nat` and the opaque constant `op : Nat := Nat.zero`. -/
def oEnv : Env :=
  (blockInfos natDecl false ++
    [ConstInfo.axiomInfo `ax 0 tNat false, .opaqueInfo `op 0 tNat tZ false]).foldl Env.extend
    Env.empty

theorem natEqs_of_mem : ∀ df ∈ blockEqns natDecl false, natEqs df := fun _ h => Or.inr h

theorem nil_eqs (eqs : Equation → Prop) : ∀ df ∈ ([] : List Equation), eqs df :=
  fun _ h => nomatch h

theorem nil_ops {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} : ∀ op ∈ ([] : List NatOp), op.Family ext pg E eqs U safety :=
  fun _ h => nomatch h

/-! ## Positive controls -/

theorem delta_checked (pg : ProjGuardPolicy) :
    check true pg tEnv [] [] 0 .safe 24 [.cdecl (.const `T [])] (tS (.bvar 0)) (tS (.bvar 0)) tNat =
      true := by
  cases pg
  all_goals
    rw [tEnv, Env.foldl_extend_empty]; decide +kernel

/-- **Delta**: `x : T ⊢ Nat.succ x : Nat`, where `T := Nat`: the argument's type unfolds to the
domain. -/
theorem delta_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedHasType true pg tEnv eqs 0 .safe [.cdecl (.const `T [])] (tS (.bvar 0)) tNat :=
  check_sound (nil_eqs eqs) nil_ops (delta_checked pg)

/-- Inference, whose conversion is syntactic, refuses the same term. -/
theorem delta_not_inferred (fuel : Nat) :
    infer true tEnv 0 .safe fuel [.cdecl (.const `T [])] (tS (.bvar 0)) = none := by
  rw [tEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem beta_checked (pg : ProjGuardPolicy) :
    check true pg natEnvI [] [] 0 .safe 24
      [.cdecl (.app (.lam (.sort (.succ .zero)) (.bvar 0)) tNat)] (tS (.bvar 0)) (tS (.bvar 0))
      tNat = true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- **Beta in a type**: `x : (fun α : Type => α) Nat ⊢ Nat.succ x : Nat`. -/
theorem beta_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedHasType true pg natEnvI eqs 0 .safe
      [.cdecl (.app (.lam (.sort (.succ .zero)) (.bvar 0)) tNat)] (tS (.bvar 0)) tNat :=
  check_sound (nil_eqs eqs) nil_ops (beta_checked pg)

theorem iota_checked (pg : ProjGuardPolicy) :
    check true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24 [] (recApp (tS tZ)) (tS tZ) tNat =
      true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- **Rewriting by an equation**: `Nat.rec motive Nat.zero succMinor (Nat.succ Nat.zero)` reduces
to `Nat.succ Nat.zero` by the computation rules of `Nat.succ` and of `Nat.zero`. -/
theorem iota_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg natEnvI natEqs 0 .safe [] (recApp (tS tZ)) (tS tZ) tNat :=
  check_sound natEqs_of_mem nil_ops (iota_checked pg)

theorem lit_checked (pg : ProjGuardPolicy) :
    check true pg natEnvI [] [] 0 .safe 24 [] (.lit (.natVal 2)) (tS (tS tZ)) tNat = true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- **A literal against its constructor form**: `2 ≡ Nat.succ (Nat.succ Nat.zero) : Nat`. -/
theorem lit_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq true pg natEnvI eqs 0 .safe [] (.lit (.natVal 2)) (tS (tS tZ)) tNat :=
  check_sound (nil_eqs eqs) nil_ops (lit_checked pg)

theorem sort_max_checked (pg : ProjGuardPolicy) :
    check true pg Env.empty [] [] 1 .safe 24 [] (.sort (.max (.param 0) (.param 0)))
      (.sort (.param 0)) (.sort (.succ (.param 0))) = true := by
  cases pg
  all_goals
    decide +kernel

/-- **Levels compared by the decision procedure**: `Sort (max u u) ≡ Sort u : Sort (u + 1)`. -/
theorem sort_max_typed (ext : Bool) (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq ext pg Env.empty eqs 1 .safe [] (.sort (.max (.param 0) (.param 0)))
      (.sort (.param 0)) (.sort (.succ (.param 0))) := by
  cases ext
  · exact check_sound (nil_eqs eqs) nil_ops (fuel := 24) (by cases pg <;> decide +kernel)
  · exact check_sound (nil_eqs eqs) nil_ops (sort_max_checked pg)

theorem eta_checked (pg : ProjGuardPolicy) :
    check true pg natEnvI [] [] 0 .safe 24 [.cdecl (.forallE tNat tNat)]
      (.lam tNat (.app (.bvar 1) (.bvar 0))) (.bvar 0) (.forallE tNat tNat) = true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- **Function eta**: `f : Nat → Nat ⊢ fun x => f x ≡ f : Nat → Nat`. -/
theorem eta_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq true pg natEnvI eqs 0 .safe [.cdecl (.forallE tNat tNat)]
      (.lam tNat (.app (.bvar 1) (.bvar 0))) (.bvar 0) (.forallE tNat tNat) :=
  check_sound (nil_eqs eqs) nil_ops (eta_checked pg)

theorem irrel_checked (pg : ProjGuardPolicy) :
    check true pg Env.empty [] [] 0 .safe 24
      [.cdecl (.bvar 1), .cdecl (.bvar 0), .cdecl (.sort .zero)] (.bvar 0) (.bvar 1) (.bvar 2) =
      true := by
  cases pg
  all_goals
    decide +kernel

/-- **Proof irrelevance**: `P : Prop, h₁ : P, h₂ : P ⊢ h₂ ≡ h₁ : P`. -/
theorem irrel_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq true pg Env.empty eqs 0 .safe
      [.cdecl (.bvar 1), .cdecl (.bvar 0), .cdecl (.sort .zero)] (.bvar 0) (.bvar 1) (.bvar 2) :=
  check_sound (nil_eqs eqs) nil_ops (irrel_checked pg)

/-! ## Negative controls

Each refusal holds at every fuel: the comparison reaches proof irrelevance only, whose first side
has a type in a sort other than `Prop`. It takes no step, so it never reads the rest of a chain,
which the proofs leave as `fun _ => .out`. -/

/-- Proof irrelevance with a refusing fallback has no result for `h` when the search's answers
about `h` and its type give a sort that is not `Prop`, or end with the fuel. -/
theorem irrelOrElse_none {U : Nat} {rec : Task → Res Expr} {Γ : List LocalDecl}
    {h h' p : Expr} {u : VLevel}
    (h₁ : rec (.synth Γ h h) = .out ∨ rec (.synth Γ h h) = .ok p)
    (h₂ : rec (.synth Γ p p) = .out ∨ rec (.synth Γ p p) = .ok (.sort u))
    (hu : ¬ (u.WF U ∧ u ≈ .zero)) :
    (irrelOrElse U rec Γ h h' (fun _ => .no)).toOption = none := by
  unfold irrelOrElse
  split
  · rcases h₁ with h₁ | h₁
    · rw [h₁]; rfl
    · rw [h₁]
      have hp : (isProp U rec Γ p).toOption = none := by
        unfold isProp
        rcases h₂ with h₂ | h₂
        · rw [h₂]; rfl
        · rw [h₂]
          show (Res.guard (decide (u.WF U ∧ u ≈ .zero))).toOption = none
          rw [decide_eq_false hu]; rfl
      show ((isProp U rec Γ p).bindElse _ (fun _ => .no)).toOption = none
      cases hq : isProp U rec Γ p with
      | ok _ => rw [hq] at hp; cases hp
      | no => rfl
      | out => rfl
  · rfl

/-- A search that ends in a refusal whatever it first finds has no result. -/
theorem toOption_bind_no {α β : Type} (x : Res α) :
    (x.bind fun _ => (Res.no : Res β)).toOption = none := by
  cases x <;> rfl

section TrueFalse

/-- `Bool` read through `nameEqB`. -/
abbrev bEnv : Env := Env.ofInfos (blockInfos boolDecl false)

theorem tf_step (pg : ProjGuardPolicy) (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    synthStep true pg bEnv [] [] 0 .safe rec tail [] (.const `Bool.true [])
      (.const `Bool.false []) =
      irrelOrElse 0 rec [] (.const `Bool.true []) (.const `Bool.false []) (fun _ => .no) := rfl

theorem tt_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg bEnv [] [] 0 .safe n (.synth [] (.const `Bool.true [])
      (.const `Bool.true [])) = .out ∨
    run true pg bEnv [] [] 0 .safe n (.synth [] (.const `Bool.true [])
      (.const `Bool.true [])) = .ok (.const `Bool [])
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

theorem bool_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg bEnv [] [] 0 .safe n (.synth [] (.const `Bool [])
      (.const `Bool [])) = .out ∨
    run true pg bEnv [] [] 0 .safe n (.synth [] (.const `Bool [])
      (.const `Bool [])) = .ok (.sort (.succ .zero))
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

/-- **`Bool.true ≢ Bool.false`** is never returned. -/
theorem true_false_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg boolEnv [] [] 0 .safe fuel [] (.const `Bool.true []) (.const `Bool.false []) =
      none := by
  rw [boolEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | n + 1 =>
    exact (congrArg Res.toOption (tf_step pg _ fun _ _ => .out)).trans
      (irrelOrElse_none (tt_diag pg n) (bool_diag pg n) (by decide))

end TrueFalse

section Sorts

theorem s01_step (pg : ProjGuardPolicy) (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    synthStep true pg Env.empty [] [] 0 .safe rec tail [] (.sort .zero) (.sort (.succ .zero)) =
      .no := rfl

theorem sort_diag (pg : ProjGuardPolicy) (l : VLevel) (hl : l.WF 0) :
    ∀ n, run true pg Env.empty [] [] 0 .safe n (.synth [] (.sort l) (.sort l)) = .out ∨
      run true pg Env.empty [] [] 0 .safe n (.synth [] (.sort l) (.sort l)) = .ok (.sort (.succ l))
  | 0 => .inl rfl
  | n + 1 => .inr <| by
    rw [run_diag_eq]
    simp only [cong]
    rw [ite_eq_left ⟨hl, hl, rfl⟩]

/-- **`Sort 0 ≢ Sort 1`**: the levels are not equivalent, at every fuel. -/
theorem sort_zero_one_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg Env.empty [] [] 0 .safe fuel [] (.sort .zero) (.sort (.succ .zero)) = none := by
  match fuel with
  | 0 => rfl
  | n + 1 => exact congrArg Res.toOption (s01_step pg (run true pg Env.empty [] [] 0 .safe n) fun _ _ => .out)

end Sorts

section Opaque

/-- `oEnv` read through `nameEqB`. -/
abbrev oEnv' : Env := Env.ofInfos (blockInfos natDecl false ++
    [ConstInfo.axiomInfo `ax 0 tNat false, .opaqueInfo `op 0 tNat tZ false])

theorem op_step (pg : ProjGuardPolicy) (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    synthStep true pg oEnv' [] [] 0 .safe rec tail [] (.const `op []) tZ =
      irrelOrElse 0 rec [] (.const `op []) tZ (fun _ => .no) := rfl

theorem ax_step (pg : ProjGuardPolicy) (rec : Task → Res Expr) (tail : Bool → Task → Res Expr) :
    synthStep true pg oEnv' [] [] 0 .safe rec tail [] (.const `ax []) tZ =
      irrelOrElse 0 rec [] (.const `ax []) tZ (fun _ => .no) := rfl

theorem op_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg oEnv' [] [] 0 .safe n (.synth [] (.const `op []) (.const `op [])) = .out ∨
      run true pg oEnv' [] [] 0 .safe n (.synth [] (.const `op []) (.const `op [])) = .ok tNat
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

theorem ax_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg oEnv' [] [] 0 .safe n (.synth [] (.const `ax []) (.const `ax [])) = .out ∨
      run true pg oEnv' [] [] 0 .safe n (.synth [] (.const `ax []) (.const `ax [])) = .ok tNat
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

theorem nat_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg oEnv' [] [] 0 .safe n (.synth [] tNat tNat) = .out ∨
      run true pg oEnv' [] [] 0 .safe n (.synth [] tNat tNat) = .ok (.sort (.succ .zero))
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

/-- **An opaque constant never unfolds**: `op ≢ Nat.zero`, though `op := Nat.zero`. -/
theorem opaque_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg oEnv [] [] 0 .safe fuel [] (.const `op []) tZ = none := by
  rw [oEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | n + 1 =>
    exact (congrArg Res.toOption (op_step pg _ fun _ _ => .out)).trans
      (irrelOrElse_none (op_diag pg n) (nat_diag pg n) (by decide))

/-- **An axiom never unfolds**: `ax ≢ Nat.zero`. -/
theorem axiom_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg oEnv [] [] 0 .safe fuel [] (.const `ax []) tZ = none := by
  rw [oEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | n + 1 =>
    exact (congrArg Res.toOption (ax_step pg _ fun _ _ => .out)).trans
      (irrelOrElse_none (ax_diag pg n) (nat_diag pg n) (by decide))

end Opaque

/-- **Without the extensions a projection is never typed**, in any environment and context. -/
theorem proj_refused_without_ext (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (fuel : Nat) (Γ : List LocalDecl) (tn : Name) (i : Nat)
    (s : Expr) : synth false pg E eqL [] U safety fuel Γ (.proj tn i s) (.proj tn i s) = none := by
  match fuel with
  | 0 => rfl
  | n + 1 =>
    show (run false pg E eqL [] U safety (n + 1) (.synth Γ (.proj tn i s) (.proj tn i s))).toOption = none
    rw [run_diag_eq]
    simp only [cong]
    split
    · exact toOption_bind_no _
    · rfl

/-! ## Projections and structure eta -/

/-- `Bool`. -/
def tB : Expr := .const `Bool []
/-- `Pt`, a structure with one field of type `Bool`. -/
def tPt : Expr := .const `Pt []

theorem ptEnv_eq :
    ptEnv = Env.ofInfos (blockInfos boolDecl false ++ blockInfos ptDecl false) := by
  rw [ptEnv, boolEnv, ← List.foldl_append, Env.foldl_extend_empty]

theorem proj_checked (pg : ProjGuardPolicy) :
    check true pg ptEnv [] [] 0 .safe 24 [.cdecl tPt] (.proj `Pt 0 (.bvar 0))
      (.proj `Pt 0 (.bvar 0)) tB = true := by
  cases pg
  all_goals
    rw [ptEnv_eq]; decide +kernel

/-- **A projection**: `p : Pt ⊢ p.0 : Bool`. -/
theorem proj_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedHasType true pg ptEnv eqs 0 .safe [.cdecl tPt] (.proj `Pt 0 (.bvar 0)) tB :=
  check_sound (nil_eqs eqs) nil_ops (proj_checked pg)

/-- The context `P : Prop, Q : Prop, h : P ∧ Q`. -/
def andCtx : List LocalDecl :=
  [.cdecl (.app (.app (.const `And []) (.bvar 1)) (.bvar 0)), .cdecl (.sort .zero),
    .cdecl (.sort .zero)]

theorem and_proj_checked (pg : ProjGuardPolicy) :
    check true pg andEnv [] [] 0 .safe 24 andCtx (.proj `And 0 (.bvar 0)) (.proj `And 0 (.bvar 0))
      (.bvar 2) = true ∧
    check true pg andEnv [] [] 0 .safe 24 andCtx (.proj `And 1 (.bvar 0)) (.proj `And 1 (.bvar 0))
      (.bvar 1) = true := by
  cases pg
  all_goals
    rw [andEnv, Env.foldl_extend_empty]
    decide +kernel

/-- **The projections of a proof of a conjunction**: `h : P ∧ Q ⊢ h.0 : P` and `h.1 : Q`. The
structure is a proposition, and so are its fields. -/
theorem and_proj_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedHasType true pg andEnv eqs 0 .safe andCtx (.proj `And 0 (.bvar 0)) (.bvar 2) ∧
    TypedHasType true pg andEnv eqs 0 .safe andCtx (.proj `And 1 (.bvar 0)) (.bvar 1) :=
  ⟨check_sound (nil_eqs eqs) nil_ops (and_proj_checked pg).1,
    check_sound (nil_eqs eqs) nil_ops (and_proj_checked pg).2⟩

theorem projBeta_checked (pg : ProjGuardPolicy) :
    check true pg ptEnv [] [] 0 .safe 24 []
      (.proj `Pt 0 (.app (.const `Pt.mk []) (.const `Bool.true []))) (.const `Bool.true []) tB =
      true := by
  cases pg
  all_goals
    rw [ptEnv_eq]; decide +kernel

/-- **A projection of a constructor application**: `(Pt.mk Bool.true).0 ≡ Bool.true : Bool`. -/
theorem projBeta_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq true pg ptEnv eqs 0 .safe []
      (.proj `Pt 0 (.app (.const `Pt.mk []) (.const `Bool.true []))) (.const `Bool.true []) tB :=
  check_sound (nil_eqs eqs) nil_ops (projBeta_checked pg)

theorem structEta_checked (pg : ProjGuardPolicy) :
    check true pg ptEnv [] [] 0 .safe 24 [.cdecl tPt] (.bvar 0)
      (.app (.const `Pt.mk []) (.proj `Pt 0 (.bvar 0))) tPt = true := by
  cases pg
  all_goals
    rw [ptEnv_eq]; decide +kernel

/-- **Structure eta**: `p : Pt ⊢ p ≡ Pt.mk p.0 : Pt`. -/
theorem structEta_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedDefEq true pg ptEnv eqs 0 .safe [.cdecl tPt] (.bvar 0)
      (.app (.const `Pt.mk []) (.proj `Pt 0 (.bvar 0))) tPt :=
  check_sound (nil_eqs eqs) nil_ops (structEta_checked pg)

section BoolProj

theorem bool_proj_step (pg : ProjGuardPolicy) (rec : Task → Res Expr)
    (tail : Bool → Task → Res Expr) :
    synthStep true pg bEnv [] [] 0 .safe rec tail [.cdecl tB] (.proj `Bool 0 (.bvar 0))
      (.proj `Bool 0 (.bvar 0)) =
      (rec (.synth [.cdecl tB] (.bvar 0) (.bvar 0))).bind fun _ => .no := rfl

/-- **`Bool` has no projection**: it has two constructors. -/
theorem bool_proj_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg boolEnv [] [] 0 .safe fuel [.cdecl tB] (.proj `Bool 0 (.bvar 0))
      (.proj `Bool 0 (.bvar 0)) = none := by
  rw [boolEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | n + 1 =>
    exact (congrArg Res.toOption
      (bool_proj_step pg (run true pg bEnv [] [] 0 .safe n) fun _ _ => .out)).trans
      (toOption_bind_no _)

theorem bool_eta_step (pg : ProjGuardPolicy) (rec : Task → Res Expr)
    (tail : Bool → Task → Res Expr) :
    synthStep true pg bEnv [] [] 0 .safe rec tail [.cdecl tB] (.bvar 0) (.const `Bool.true []) =
      irrelOrElse 0 rec [.cdecl tB] (.bvar 0) (.const `Bool.true []) (fun _ => .no) := rfl

theorem bvar_diag (pg : ProjGuardPolicy) :
    ∀ n, run true pg bEnv [] [] 0 .safe n (.synth [.cdecl tB] (.bvar 0) (.bvar 0)) = .out ∨
      run true pg bEnv [] [] 0 .safe n (.synth [.cdecl tB] (.bvar 0) (.bvar 0)) = .ok tB
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

theorem bool_diag' (pg : ProjGuardPolicy) :
    ∀ n, run true pg bEnv [] [] 0 .safe n (.synth [.cdecl tB] tB tB) = .out ∨
      run true pg bEnv [] [] 0 .safe n (.synth [.cdecl tB] tB tB) = .ok (.sort (.succ .zero))
  | 0 => .inl rfl
  | _ + 1 => .inr rfl

/-- **`Bool` has no structure eta**: a variable of type `Bool` is not `Bool.true`. -/
theorem bool_structEta_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    synth true pg boolEnv [] [] 0 .safe fuel [.cdecl tB] (.bvar 0) (.const `Bool.true []) =
      none := by
  rw [boolEnv, Env.foldl_extend_empty]
  match fuel with
  | 0 => rfl
  | n + 1 =>
    exact (congrArg Res.toOption (bool_eta_step pg _ fun _ _ => .out)).trans
      (irrelOrElse_none (bvar_diag pg n) (bool_diag' pg n) (by decide))

end BoolProj

/-- `Nat` and the records of `inductive PBox : Prop | mk : Nat → PBox`. -/
def pboxEnv : Env :=
  (blockInfos natDecl false ++
    [ConstInfo.inductInfo `PBox 0 (.sort .zero) 0 0 0 [`PBox] [`PBox.mk] false false false,
      .ctorInfo `PBox.mk 0 (.forallE tNat (.const `PBox [])) `PBox 0 0 1 false]).foldl
    Env.extend Env.empty

/-- **A field of type `Nat` is not projected out of a structure in `Prop`**, at the fuel at which
the fields of `And` are (`and_proj_typed`): the structure's level is `0`, and the field's sort is
`Type`. -/
theorem pbox_proj_no (pg : ProjGuardPolicy) :
    (run true pg pboxEnv [] [] 0 .safe 24 (.synth [.cdecl (.const `PBox [])]
      (.proj `PBox 0 (.bvar 0)) (.proj `PBox 0 (.bvar 0)))).isNo = true := by
  cases pg
  all_goals
    rw [pboxEnv, Env.foldl_extend_empty]; decide +kernel

theorem pbox_proj_refused (pg : ProjGuardPolicy) :
    synth true pg pboxEnv [] [] 0 .safe 24 [.cdecl (.const `PBox [])] (.proj `PBox 0 (.bvar 0))
      (.proj `PBox 0 (.bvar 0)) = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true (pbox_proj_no pg))

/-- The refusal has fuel to spare, so it holds at every larger fuel (`Check.run_no_mono`). -/
theorem pbox_proj_refused_ge (pg : ProjGuardPolicy) {fuel : Nat} (h : 24 ≤ fuel) :
    synth true pg pboxEnv [] [] 0 .safe fuel [.cdecl (.const `PBox [])]
      (.proj `PBox 0 (.bvar 0)) (.proj `PBox 0 (.bvar 0)) = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true (pbox_proj_no pg))

/-! ## The dependent-field guard

The kernel's `infer_proj` walks a proof's constructor type and, past a field the rest of the
telescope mentions, requires that field to be a proof; the checker's `projGuard` does the same. -/

/-- The records of `inductive PDep (P : Prop) : Prop | mk : (A : Type) → (A → P) → P → PDep P`:
the rest of the constructor's telescope after `A` mentions `A`, a type; the last field's type, `P`,
does not. -/
def pdepEnv : Env :=
  [ConstInfo.inductInfo `PDep 0 (.forallE (.sort .zero) (.sort .zero)) 1 0 0 [`PDep] [`PDep.mk]
      false false false,
    .ctorInfo `PDep.mk 0
      (.forallE (.sort .zero) (.forallE (.sort (.succ .zero))
        (.forallE (.forallE (.bvar 0) (.bvar 2))
          (.forallE (.bvar 2) (.app (.const `PDep []) (.bvar 3))))))
      `PDep 0 1 3 false].foldl Env.extend Env.empty

/-- `P : Prop, s : PDep P`. -/
def pdepCtx : List LocalDecl := [.cdecl (.app (.const `PDep []) (.bvar 0)), .cdecl (.sort .zero)]

/-- **A field past a dependent field that is a type is not projected out of a proof**, under both
policies, as the kernel's `infer_proj` refuses it: in `s : PDep P ⊢ s.2`, the rest of the
telescope depends on the field `A : Type`, which is not a proposition. The projected field's own
type, `P`, is a proposition that mentions neither `A` nor `s.0`, so only the dependence guard
refuses: with the guard removed the checker types `s.2 : P`. -/
theorem pdep_proj_no (pg : ProjGuardPolicy) :
    (run true pg pdepEnv [] [] 0 .safe 24 (.synth pdepCtx
      (.proj `PDep 2 (.bvar 0)) (.proj `PDep 2 (.bvar 0)))).isNo = true := by
  cases pg
  all_goals
    rw [pdepEnv, Env.foldl_extend_empty]; decide +kernel

theorem pdep_proj_refused (pg : ProjGuardPolicy) :
    synth true pg pdepEnv [] [] 0 .safe 24 pdepCtx (.proj `PDep 2 (.bvar 0))
      (.proj `PDep 2 (.bvar 0)) = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true (pdep_proj_no pg))

/-- The refusal has fuel to spare, so it holds at every larger fuel (`Check.run_no_mono`). -/
theorem pdep_proj_refused_ge (pg : ProjGuardPolicy) {fuel : Nat} (h : 24 ≤ fuel) :
    synth true pg pdepEnv [] [] 0 .safe fuel pdepCtx (.proj `PDep 2 (.bvar 0))
      (.proj `PDep 2 (.bvar 0)) = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true (pdep_proj_no pg))

/-- The records of `inductive PDepP (P : Prop) (Q : P → Prop) : Prop | mk : (h : P) → Q h →
PDepP P Q`: the rest of the telescope after `h` mentions `h`, a proof. -/
def pdepPEnv : Env :=
  [ConstInfo.inductInfo `PDepP 0
      (.forallE (.sort .zero) (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))) 2 0 0
      [`PDepP] [`PDepP.mk] false false false,
    .ctorInfo `PDepP.mk 0
      (.forallE (.sort .zero) (.forallE (.forallE (.bvar 0) (.sort .zero))
        (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.app (.const `PDepP []) (.bvar 3)) (.bvar 2))))))
      `PDepP 0 2 2 false].foldl Env.extend Env.empty

/-- `P : Prop, Q : P → Prop, s : PDepP P Q`. -/
def pdepPCtx : List LocalDecl :=
  [.cdecl (.app (.app (.const `PDepP []) (.bvar 1)) (.bvar 0)),
    .cdecl (.forallE (.bvar 0) (.sort .zero)), .cdecl (.sort .zero)]

theorem pdepP_proj_checked (pg : ProjGuardPolicy) :
    check true pg pdepPEnv [] [] 0 .safe 24 pdepPCtx (.proj `PDepP 1 (.bvar 0))
      (.proj `PDepP 1 (.bvar 0)) (.app (.bvar 1) (.proj `PDepP 0 (.bvar 0))) = true := by
  cases pg
  all_goals
    rw [pdepPEnv, Env.foldl_extend_empty]; decide +kernel

/-- **A field past a dependent field that is a proof is projected out of a proof**, the positive
twin of `pdep_proj_refused`: `s : PDepP P Q ⊢ s.1 : Q s.0`. -/
theorem pdepP_proj_typed (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    TypedHasType true pg pdepPEnv eqs 0 .safe pdepPCtx (.proj `PDepP 1 (.bvar 0))
      (.app (.bvar 1) (.proj `PDepP 0 (.bvar 0))) :=
  check_sound (nil_eqs eqs) nil_ops (pdepP_proj_checked pg)

/-! ## Negative controls of the block check -/

open BlockCheckControls in
/-- **A field above the block's level is refused**, at every fuel. -/
theorem big_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    Check.checkB true pg Env.empty ((typeInfos bigDecl false).foldl Env.extend Env.empty) [] .safe
      fuel bigDecl = false := by
  rw [Env.foldl_extend_empty]
  cases fuel <;> rfl

open BlockCheckControls in
/-- **A negative occurrence is refused**, read as a non-recursive field, at every fuel. -/
theorem neg_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    Check.checkB true pg Env.empty ((typeInfos negDecl false).foldl Env.extend Env.empty) [] .safe
      fuel negDecl = false := by
  rw [Env.foldl_extend_empty]
  cases fuel <;> rfl

open BlockCheckControls in
/-- **A negative occurrence is refused**, read as a recursive field, at every fuel. -/
theorem neg_rec_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    Check.checkB true pg Env.empty ((typeInfos negRecDecl false).foldl Env.extend Env.empty) []
      .safe fuel negRecDecl = false := by
  rw [Env.foldl_extend_empty]
  cases fuel <;> rfl

open BlockCheckControls in
/-- **A field above the block's level refuses the block's claims at every fuel**, at no fuel
too: the refusal is the claims' answer though the sorts' searches end there, so the refusal is
final from the first fuel on. -/
theorem big_claims_no (pg : ProjGuardPolicy) (fuel : Nat) :
    Block.blockClaims (sortOf true pg Env.empty [] .safe fuel)
      (sortOf true pg ((typeInfos bigDecl false).foldl Env.extend Env.empty) [] .safe fuel)
      bigDecl = .no := by
  rw [Env.foldl_extend_empty]
  cases fuel <;> rfl

/-- **Constructors are checked where the type formers are declared**: with no type former in
scope, `Bool`'s constructors are refused, at every fuel. -/
theorem bool_without_former_refused (pg : ProjGuardPolicy) (fuel : Nat) :
    Check.checkB true pg Env.empty Env.empty [] .safe fuel boolDecl = false := by
  cases fuel <;> rfl

/-- **No block that passes the check installs the forged record of `Bool`**, whatever the fuel:
a block with distinct names, none of them the quotient's, that passes the check from the empty
environment is admitted, and no admission reaches the forged record. -/
theorem checked_not_forged {ext : Bool} {pg : ProjGuardPolicy} {decl : InductDecl} {fuel : Nat}
    (h : Check.checkB ext pg Env.empty ((typeInfos decl false).foldl Env.extend Env.empty) [] .safe
      fuel decl = true)
    (hnotq : ∀ ci ∈ blockInfos decl false, isQuotFamily ci.name = false)
    (hnodup : ((blockInfos decl false).map ConstInfo.name).Nodup) :
    (blockInfos decl false).foldl Env.extend Env.empty ≠ forgedBoolEnv := fun he =>
  forged_bool_step_refused (pg := pg) (policy := {}) _
    (he ▸ admit_of_checkB (eqs := fun _ => False) (nil_eqs _) h (fun h => nomatch h) hnotq
      (fun _ _ => rfl) hnodup)

/-- **Under the forged record of `Bool`, the checker compares `Bool.true` with `Bool.false`**, by
structure eta, as the specification does (`forged_derives_true_eq_false`): the record lists
`Bool.false` as the only constructor. The refusal belongs to admission (`checked_not_forged`). -/
theorem forged_true_false_checked (pg : ProjGuardPolicy) :
    check true pg forgedBoolEnv [] [] 0 .safe 24 [] (.const `Bool.true []) (.const `Bool.false [])
      tB = true := by
  cases pg
  all_goals
    rw [forgedBoolEnv, Env.foldl_extend_empty, forgedBoolInfos]
    decide +kernel

/-! ## Major premises

The kernel reduces a recursor's major premise before it applies a computation rule: it expands a
literal, and it replaces a major premise that does not reduce by a constructor application, for a
`K`-like type by proof irrelevance and for a structure by eta. -/

theorem iota_lit_checked (pg : ProjGuardPolicy) :
    check true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24 [] (recApp (.lit (.natVal 1)))
      (tS tZ)
      tNat = true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- **A literal major premise**: `Nat.rec motive Nat.zero succMinor 1 ≡ Nat.succ Nat.zero`, the
literal read as `Nat.succ 0`. -/
theorem iota_lit_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg natEnvI natEqs 0 .safe [] (recApp (.lit (.natVal 1))) (tS tZ) tNat :=
  check_sound natEqs_of_mem nil_ops (iota_lit_checked pg)

/-- **A computation rule does not fire on a variable**: `x : Nat ⊢ Nat.rec motive Nat.zero
succMinor x ≢ Nat.zero`, at the fuel of the positive controls. The variable takes no step, and
`Nat`, with two constructors, has no constructor to replace it. -/
theorem iota_stuck_no (pg : ProjGuardPolicy) :
    (run true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24
      (.synth [.cdecl tNat] (recApp (.bvar 0)) tZ)).isNo = true := by
  cases pg
  all_goals
    rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

theorem iota_stuck_refused (pg : ProjGuardPolicy) :
    synth true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24 [.cdecl tNat] (recApp (.bvar 0))
      tZ = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true (iota_stuck_no pg))

/-- The refusal has fuel to spare, so it holds at every larger fuel. -/
theorem iota_stuck_refused_ge (pg : ProjGuardPolicy) {fuel : Nat} (h : 24 ≤ fuel) :
    synth true pg natEnvI (blockEqns natDecl false) [] 0 .safe fuel [.cdecl tNat] (recApp (.bvar 0))
      tZ = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true (iota_stuck_no pg))

/-- `@Eq.{u} A a b`. -/
def eqT (A a b : Expr) : Expr := .app (.app (.app (.const eqName [.param 0]) A) a) b

/-- `Eq.rec.{u, u} α a (fun b _ => α) a idx maj`, in a context with `α` and `a` at the de Bruijn
indices `k + 2` and `k + 1`. -/
def eqRecApp (k : Nat) (idx maj : Expr) : Expr :=
  (Expr.const (recName eqName) [.param 0, .param 0]).appN
    [.bvar (k + 2), .bvar (k + 1),
      .lam (.bvar (k + 2)) (.lam (eqT (.bvar (k + 3)) (.bvar (k + 2)) (.bvar 0)) (.bvar (k + 4))),
      .bvar (k + 1), idx, maj]

/-- `α : Sort u, a : α, h : a = a`. -/
def kCtx : List LocalDecl :=
  [.cdecl (eqT (.bvar 1) (.bvar 0) (.bvar 0)), .cdecl (.bvar 0), .cdecl (.sort (.param 0))]

theorem eqEqs_of_mem : ∀ df ∈ blockEqns eqDecl false, eqEqs df := fun _ h => Or.inr h

theorem k_checked (pg : ProjGuardPolicy) :
    check true pg eqEnvI (blockEqns eqDecl false) [] 1 .safe 24 kCtx
      (eqRecApp 0 (.bvar 1) (.bvar 0))
      (.bvar 1) (.bvar 2) = true := by
  cases pg
  all_goals
    rw [eqEnvI, Env.foldl_extend_empty]
    decide +kernel

/-- **A `K`-like major premise**: `h : a = a ⊢ Eq.rec (motive := fun _ _ => α) a h ≡ a : α`. The
proof `h` equals `Eq.refl a` by proof irrelevance. -/
theorem k_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg eqEnvI eqEqs 1 .safe kCtx (eqRecApp 0 (.bvar 1) (.bvar 0)) (.bvar 1)
      (.bvar 2) :=
  check_sound eqEqs_of_mem nil_ops (k_checked pg)

theorem k_index_checked (pg : ProjGuardPolicy) :
    check true pg eqEnvI (blockEqns eqDecl false) [] 1 .safe 24 kCtx
      (eqRecApp 0 (.app (.lam (.bvar 2) (.bvar 0)) (.bvar 1))
        ((Expr.const eqReflName [.param 0]).appN [.bvar 2, .bvar 1]))
      (.bvar 1) (.bvar 2) = true := by
  cases pg
  all_goals
    rw [eqEnvI, Env.foldl_extend_empty]
    decide +kernel

/-- **An index that converts**: `Eq.rec … ((fun x => x) a) (Eq.refl a) ≡ a : α`. The computation
rule repeats `a` at the index; the index met there is compared with `a`. -/
theorem k_index_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg eqEnvI eqEqs 1 .safe kCtx
      (eqRecApp 0 (.app (.lam (.bvar 2) (.bvar 0)) (.bvar 1))
        ((Expr.const eqReflName [.param 0]).appN [.bvar 2, .bvar 1]))
      (.bvar 1) (.bvar 2) :=
  check_sound eqEqs_of_mem nil_ops (k_index_checked pg)

/-- `α : Sort u, a : α, b : α, h : a = b`. -/
def kCtx' : List LocalDecl :=
  [.cdecl (eqT (.bvar 2) (.bvar 1) (.bvar 0)), .cdecl (.bvar 1), .cdecl (.bvar 0),
    .cdecl (.sort (.param 0))]

/-- **`K` does not fire on a proof of `a = b`**: `Eq.rec … b h ≢ a`, at the fuel of the positive
controls. `Eq.refl a` proves `a = a`, which does not convert to `a = b`. -/
theorem k_no (pg : ProjGuardPolicy) :
    (run true pg eqEnvI (blockEqns eqDecl false) [] 1 .safe 24
      (.synth kCtx' (eqRecApp 1 (.bvar 1) (.bvar 0)) (.bvar 2))).isNo = true := by
  cases pg
  all_goals
    rw [eqEnvI, Env.foldl_extend_empty]
    decide +kernel

theorem k_refused (pg : ProjGuardPolicy) :
    synth true pg eqEnvI (blockEqns eqDecl false) [] 1 .safe 24 kCtx'
      (eqRecApp 1 (.bvar 1) (.bvar 0))
      (.bvar 2) = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true (k_no pg))

/-- The refusal has fuel to spare, so it holds at every larger fuel. -/
theorem k_refused_ge (pg : ProjGuardPolicy) {fuel : Nat} (h : 24 ≤ fuel) :
    synth true pg eqEnvI (blockEqns eqDecl false) [] 1 .safe fuel kCtx'
      (eqRecApp 1 (.bvar 1) (.bvar 0)) (.bvar 2) = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true (k_no pg))

/-- `Pt.rec.{1} (motive := fun _ => Bool) (fun b => b) maj`. -/
def ptRecApp (maj : Expr) : Expr :=
  (Expr.const (recName `Pt) [.succ .zero]).appN [.lam tPt tB, .lam tB (.bvar 0), maj]

theorem ptEqs_of_mem : ∀ df ∈ blockEqns ptDecl false, ptEqs df := fun _ h => Or.inr h

theorem pt_rec_eta_checked (pg : ProjGuardPolicy) :
    check true pg ptEnv (blockEqns ptDecl false) [] 0 .safe 24 [.cdecl tPt] (ptRecApp (.bvar 0))
      (.proj `Pt 0 (.bvar 0)) tB = true := by
  cases pg
  all_goals
    rw [ptEnv_eq]
    decide +kernel

/-- **A structure's major premise**: `p : Pt ⊢ Pt.rec (fun b => b) p ≡ p.0 : Bool`. The variable
`p` is expanded to `Pt.mk p.0` by structure eta. -/
theorem pt_rec_eta_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg ptEnv ptEqs 0 .safe [.cdecl tPt] (ptRecApp (.bvar 0))
      (.proj `Pt 0 (.bvar 0)) tB :=
  check_sound ptEqs_of_mem nil_ops (pt_rec_eta_checked pg)

/-! ## The projection policy

`structure Wrap.{u} (α : Sort u) : Sort u` has one field `val : α`. Its level `u` is not `0`, but
may be: Lean's kernel projects `val` at every `u` (`semEqZero`); the stricter policy projects
only from a structure whose level is never `0`, or a field in `Prop`. -/

/-- `structure Wrap.{u} (α : Sort u) : Sort u where val : α`. -/
def wrapDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0)]
  types := [{ name := `Wrap, type := .forallE (.sort (.param 0)) (.sort (.param 0)), indices := [],
              level := .param 0,
              ctors := [⟨`Wrap.mk, [.sort (.param 0)],
                [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩] }]

theorem wrap_checked (pg : ProjGuardPolicy) :
    Check.checkB true pg Env.empty ((typeInfos wrapDecl false).foldl Env.extend Env.empty) []
      .safe 24 wrapDecl = true := by
  cases pg
  all_goals
    rw [Env.foldl_extend_empty]; decide +kernel

theorem wrap_names :
    (blockInfos wrapDecl false).map ConstInfo.name = [`Wrap, `Wrap.mk, recName `Wrap] := rfl

theorem wrap_nodup : ((blockInfos wrapDecl false).map ConstInfo.name).Nodup := by
  rw [wrap_names]; simp [recName]

theorem wrap_notQuot : ∀ ci ∈ blockInfos wrapDecl false, isQuotFamily ci.name = false := by
  intro ci hci
  have hn : ci.name ∈ [`Wrap, `Wrap.mk, recName `Wrap] := by
    rw [← wrap_names]; exact List.mem_map_of_mem hci
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with h | h | h <;> rw [h] <;>
    simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-- `Wrap`, admitted from the empty environment. -/
def wrapEnv : Env := (blockInfos wrapDecl false).foldl Env.extend Env.empty

/-- **`Wrap` is admitted** from the check, under either policy. -/
theorem admit_wrap (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False)
      (wrapEnv, fun df => False ∨ df ∈ blockEqns wrapDecl false) :=
  admit_of_checkB (nil_eqs _) (wrap_checked pg) (fun h => nomatch h) wrap_notQuot
    (fun _ _ => rfl) wrap_nodup

/-- **`Wrap`'s claims end with the fuel at no fuel**: no part refuses them, so the check fails
there without a refusal, and passes with fuel to spare (`wrap_checked`). -/
theorem wrap_claims_out (pg : ProjGuardPolicy) :
    Block.blockClaims (sortOf true pg Env.empty [] .safe 0)
      (sortOf true pg ((typeInfos wrapDecl false).foldl Env.extend Env.empty) [] .safe 0)
      wrapDecl = .out := by
  rw [Env.foldl_extend_empty]
  rfl

/-- `α : Sort u, w : Wrap α`. -/
def wCtx : List LocalDecl :=
  [.cdecl (.app (.const `Wrap [.param 0]) (.bvar 0)), .cdecl (.sort (.param 0))]

theorem wrap_proj_checked :
    check true .semEqZero wrapEnv [] [] 1 .safe 24 wCtx (.proj `Wrap 0 (.bvar 0))
      (.proj `Wrap 0 (.bvar 0)) (.bvar 1) = true := by
  rw [wrapEnv, Env.foldl_extend_empty]
  decide +kernel

/-- **Under the kernel's policy a structure of level `u` projects**: `w : Wrap α ⊢ w.0 : α`. -/
theorem wrap_proj_typed (eqs : Equation → Prop) :
    TypedHasType true .semEqZero wrapEnv eqs 1 .safe wCtx (.proj `Wrap 0 (.bvar 0)) (.bvar 1) :=
  check_sound (nil_eqs eqs) nil_ops wrap_proj_checked

/-- **Under the strict policy it does not**, at the fuel of the positive controls: `u` may be `0`
and the field's level `u` is not `0`, against the side condition of the specification's
projection rule under that policy. -/
theorem wrap_proj_strict_no :
    (run true .strictNeverZero wrapEnv [] [] 1 .safe 24
      (.synth wCtx (.proj `Wrap 0 (.bvar 0)) (.proj `Wrap 0 (.bvar 0)))).isNo = true := by
  rw [wrapEnv, Env.foldl_extend_empty]
  decide +kernel

theorem wrap_proj_strict_refused :
    synth true .strictNeverZero wrapEnv [] [] 1 .safe 24 wCtx (.proj `Wrap 0 (.bvar 0))
      (.proj `Wrap 0 (.bvar 0)) = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true wrap_proj_strict_no)

/-- The refusal has fuel to spare, so it holds at every larger fuel. -/
theorem wrap_proj_strict_refused_ge {fuel : Nat} (h : 24 ≤ fuel) :
    synth true .strictNeverZero wrapEnv [] [] 1 .safe fuel wCtx (.proj `Wrap 0 (.bvar 0))
      (.proj `Wrap 0 (.bvar 0)) = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true wrap_proj_strict_no)

/-! ## Acceptance: `Vec` -/

/-- **`Vec` passes the check by the checker**: its constructor's index `n + 1` is typed once the
argument `Nat : Type` converts to the domain `outParam Type`, by delta and beta. -/
theorem vec_checked (pg : ProjGuardPolicy) :
    Check.checkB true pg vecSig vecEnvT [] .safe 24 vecDecl = true := by
  cases pg
  all_goals
    rw [vecSig_eq, vecEnvT_eq]; decide +kernel

/-- **`Vec` is admitted from the check.** -/
theorem admit_vec_checked (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (vecSig, natEqs)
      ((blockInfos vecDecl false).foldl Env.extend vecSig,
        fun df => natEqs df ∨ df ∈ blockEqns vecDecl false) :=
  admit_of_checkB (nil_eqs natEqs) (vec_checked pg) (fun h => nomatch h) vec_notQuot vec_fresh
    vec_nodup

/-! ## Arithmetic on literals

`Nat.add` defined by `Nat.rec` is admitted to arithmetic: the checker decides its defining
equations over variables, and the literal family follows (`NatLitArith.NatOp.family`). A wrong
`Nat.add`, an admissible definition, is not. -/

/-- `fun x y => Nat.rec.{1} (fun _ => Nat) x (fun _ ih => Nat.succ ih) y`. -/
def addVal : Expr :=
  .lam tNat (.lam tNat
    (((((Expr.const (recName natName) [.succ .zero]).app motive).app (.bvar 1)).app
      succMinor).app (.bvar 0)))

/-- `Nat.add : Nat → Nat → Nat := addVal`. -/
def addInfo : ConstInfo := .defnInfo `Nat.add 0 (NatLitArith.binTy tNat) addVal .safe

/-- `Nat` with `Nat.add` by `Nat.rec`. -/
def addEnv : Env := (blockInfos natDecl false ++ [addInfo]).foldl Env.extend Env.empty

/-- `Nat.add : Nat → Nat → Nat := fun x y => x`, a wrong definition under the name. -/
def badAddInfo : ConstInfo :=
  .defnInfo `Nat.add 0 (NatLitArith.binTy tNat) (.lam tNat (.lam tNat (.bvar 1))) .safe

/-- `Nat` with the wrong `Nat.add`. -/
def badAddEnv : Env := (blockInfos natDecl false ++ [badAddInfo]).foldl Env.extend Env.empty

theorem addEnv_eq : addEnv = natEnvI.extend addInfo := by
  simp only [addEnv, natEnvI, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem badAddEnv_eq : badAddEnv = natEnvI.extend badAddInfo := by
  simp only [badAddEnv, natEnvI, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `Nat.add a b`. -/
abbrev tAdd (a b : Expr) : Expr := app2 `Nat.add a b

theorem natEnvI_fresh_add : natEnvI.lookup `Nat.add = none := by
  rw [natEnvI, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [nat_names]; simp [natName, natZeroName, natSuccName, recName]

theorem add_checked (pg : ProjGuardPolicy) (v : Expr)
    (h : v = addVal ∨ v = .lam tNat (.lam tNat (.bvar 1))) :
    check true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24 [] (NatLitArith.binTy tNat)
        (NatLitArith.binTy tNat) (.sort (.succ .zero)) = true ∧
      check true pg natEnvI (blockEqns natDecl false) [] 0 .safe 24 [] v v
        (NatLitArith.binTy tNat) =
        true := by
  rcases h with rfl | rfl
  all_goals
    cases pg
    all_goals
      rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

/-- A definition `Nat.add : Nat → Nat → Nat := v` checked by the checker is admitted after `Nat`. -/
theorem admit_add_of (pg : ProjGuardPolicy) (policy : AxiomPolicy) {v : Expr}
    (hv : v = addVal ∨ v = .lam tNat (.lam tNat (.bvar 1))) :
    TypedDeclStep true pg policy (natEnvI, natEqs)
      (natEnvI.extend (.defnInfo `Nat.add 0 (NatLitArith.binTy tNat) v .safe), natEqs) :=
  .addDef `Nat.add 0 (NatLitArith.binTy tNat) v .safe (.succ .zero) natEnvI_fresh_add
    (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    (fun h => nomatch h) (fun h => nomatch h) (by decide)
    (by rcases hv with rfl | rfl <;> decide)
    (check_sound natEqs_of_mem nil_ops (add_checked pg v hv).1)
    (check_sound natEqs_of_mem nil_ops (add_checked pg v hv).2)

/-- **`Nat.add` by `Nat.rec` is admitted** from the empty environment. -/
theorem addEnv_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt true pg policy (Env.empty, fun _ => False) (addEnv, natEqs) :=
  addEnv_eq ▸ .step (.step (.refl _) (admit_nat true pg policy)) (admit_add_of pg policy (.inl rfl))

/-- **The wrong `Nat.add` is admitted too**, as a definition. -/
theorem badAddEnv_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt true pg policy (Env.empty, fun _ => False) (badAddEnv, natEqs) :=
  badAddEnv_eq ▸
    .step (.step (.refl _) (admit_nat true pg policy)) (admit_add_of pg policy (.inr rfl))

/-- **`Nat.add` is admitted to arithmetic**: the checker decides `Nat.zero : Nat`,
`Nat.succ : Nat → Nat`, `Nat.add : Nat → Nat → Nat`, `Nat.add x 0 ≡ x` and
`Nat.add x (y + 1) ≡ Nat.succ (Nat.add x y)`, without arithmetic. -/
theorem add_admitted (pg : ProjGuardPolicy) :
    arithAdmit true pg addEnv (blockEqns natDecl false) 0 .safe 24 = [.add] := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **The literal family of `Nat.add`** in `addEnv`: `Nat.add m n ≡ m + n`, for all literals, in
every context (`NatLitArith.NatOp.family`, through `arithAdmit_sound`). -/
theorem add_family (pg : ProjGuardPolicy) :
    ∀ op ∈ [NatOp.add], op.Family true pg addEnv natEqs 0 .safe := by
  rw [← add_admitted pg]
  exact arithAdmit_sound (addEnv_admitted .strictNeverZero {}).envClosed_of_empty natEqs_of_mem

theorem add_lit_checked (pg : ProjGuardPolicy) :
    check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 3 [] (tAdd (litE 2) (litE 3))
      (litE 5)
      tNat = true := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **Arithmetic**: `Nat.add 2 3 ≡ 5`, by the arithmetic step, at fuel 3. -/
theorem add_lit_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd (litE 2) (litE 3)) (litE 5) tNat :=
  check_sound natEqs_of_mem (add_family pg) (add_lit_checked pg)

/-- Without the arithmetic step, the same comparison has no answer at fuel 8: its search ends with
the fuel, running through the unfolding of `Nat.add` and the unary expansion of `3`. -/
theorem add_lit_unary_refused (pg : ProjGuardPolicy) :
    check true pg addEnv (blockEqns natDecl false) [] 0 .safe 8 [] (tAdd (litE 2) (litE 3)) (litE 5)
      tNat = false := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

theorem add_big_checked (pg : ProjGuardPolicy) :
    check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 3 []
      (tAdd (litE (2 ^ 64)) (litE (2 ^ 64))) (litE (2 ^ 65)) tNat = true := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **Binary arithmetic**: `Nat.add (2 ^ 64) (2 ^ 64) ≡ 2 ^ 65`, at fuel 3: neither the
arithmetic nor the typing of the literals depends on their values. -/
theorem add_big_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd (litE (2 ^ 64)) (litE (2 ^ 64)))
      (litE (2 ^ 65)) tNat :=
  check_sound natEqs_of_mem (add_family pg) (add_big_checked pg)

theorem add_nested_checked (pg : ProjGuardPolicy) :
    check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 4 []
      (tAdd (tAdd (litE 1) (litE 1)) (litE 3)) (litE 5) tNat = true := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **An argument reduces first**: `Nat.add (Nat.add 1 1) 3 ≡ 5`, the inner sum reduced to `2`
before the outer one computes. -/
theorem add_nested_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd (tAdd (litE 1) (litE 1)) (litE 3)) (litE 5)
      tNat :=
  check_sound natEqs_of_mem (add_family pg) (add_nested_checked pg)

theorem add_numeral_checked (pg : ProjGuardPolicy) :
    check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 6 [] (tAdd (tS (litE 2)) (litE 3))
        (litE 6) tNat = true ∧
      check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 6 []
        (tAdd (tS (litE (2 ^ 64))) (litE (2 ^ 64))) (litE (2 ^ 65 + 1)) tNat = true ∧
      check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 6 [] (tAdd tZ (litE (2 ^ 64)))
        (litE (2 ^ 64)) tNat = true ∧
      check true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 6 []
        (tAdd (tS (tS (tAdd (litE 1) (litE 1)))) (litE 3)) (litE 7) tNat = true := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **Numerals in an operation's argument**, as the kernel reads them: `Nat.succ` of a literal is
its successor and `Nat.zero` is `0` there, so `Nat.add (Nat.succ 2) 3 ≡ 6`,
`Nat.add (Nat.succ (2 ^ 64)) (2 ^ 64) ≡ 2 ^ 65 + 1` and `Nat.add Nat.zero (2 ^ 64) ≡ 2 ^ 64`
compute at fuel 6, and under `Nat.succ` the argument is read again:
`Nat.add (Nat.succ (Nat.succ (Nat.add 1 1))) 3 ≡ 7`. -/
theorem add_numeral_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd (tS (litE 2)) (litE 3)) (litE 6) tNat ∧
      TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd (tS (litE (2 ^ 64))) (litE (2 ^ 64)))
        (litE (2 ^ 65 + 1)) tNat ∧
      TypedDefEq true pg addEnv natEqs 0 .safe [] (tAdd tZ (litE (2 ^ 64))) (litE (2 ^ 64))
        tNat ∧
      TypedDefEq true pg addEnv natEqs 0 .safe []
        (tAdd (tS (tS (tAdd (litE 1) (litE 1)))) (litE 3)) (litE 7) tNat :=
  have h := add_numeral_checked pg
  ⟨check_sound natEqs_of_mem (add_family pg) h.1,
    check_sound natEqs_of_mem (add_family pg) h.2.1,
    check_sound natEqs_of_mem (add_family pg) h.2.2.1,
    check_sound natEqs_of_mem (add_family pg) h.2.2.2⟩

/-- **Outside an operation's argument a successor of a literal takes no step**, with or without
delta: there a literal expands to its constructor form, the other direction. -/
theorem succ_lit_no_step (pg : ProjGuardPolicy) (δ : Bool) :
    (stepJ true pg addEnv (blockEqns natDecl false) [.add] 0 .safe
      (run true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 6) [] δ false
      (tS (litE 2))).isNo = true := by
  cases pg <;> cases δ
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- **The arithmetic step never fires on an argument that is not a literal**, for every list of
operations (`Check.arithJ_eq_some` for the general statement). -/
theorem arithJ_var (arithL : List NatOp) (c : Name) (i n : Nat) :
    arithJ arithL (app2 c (.bvar i) (litE n)) = none := rfl

theorem add_var_no (pg : ProjGuardPolicy) :
    (run true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 24
      (.synth [.cdecl tNat] (tAdd (.bvar 0) (litE 3)) (litE 3))).isNo = true := by
  cases pg
  all_goals
    rw [addEnv, Env.foldl_extend_empty]; decide +kernel

/-- At the fuel of the positive controls, `x : Nat ⊢ Nat.add x 3 ≢ 3`: the variable is not read
as `0`. The unfolding of `Nat.add` and the unary expansion of `3` run as chains of steps, and the
search ends with fuel to spare. -/
theorem add_var_refused (pg : ProjGuardPolicy) :
    synth true pg addEnv (blockEqns natDecl false) [.add] 0 .safe 24 [.cdecl tNat]
      (tAdd (.bvar 0) (litE 3)) (litE 3) = none :=
  synth_eq_none_of_no (Nat.le_refl _) (Res.isNo_eq_true (add_var_no pg))

/-- **`x : Nat ⊢ Nat.add x 3 ≢ 3` at every fuel from 24**: the refusal has fuel to spare. -/
theorem add_var_refused_ge (pg : ProjGuardPolicy) {fuel : Nat} (h : 24 ≤ fuel) :
    synth true pg addEnv (blockEqns natDecl false) [.add] 0 .safe fuel [.cdecl tNat]
      (tAdd (.bvar 0) (litE 3)) (litE 3) = none :=
  synth_eq_none_of_no h (Res.isNo_eq_true (add_var_no pg))

/-- **The wrong `Nat.add` is not admitted to arithmetic**, at the fuel of the positive control. -/
theorem badAdd_not_admitted (pg : ProjGuardPolicy) :
    arithAdmit true pg badAddEnv (blockEqns natDecl false) 0 .safe 24 = [] := by
  cases pg
  all_goals
    rw [badAddEnv, Env.foldl_extend_empty]; decide +kernel

/-- Its second equation, `Nat.add x (y + 1) ≡ Nat.succ (Nat.add x y)`, which reads
`x ≡ Nat.succ x`, is refused. -/
theorem badAdd_succ_refused (pg : ProjGuardPolicy) :
    check true pg badAddEnv (blockEqns natDecl false) [] 0 .safe 24 [.cdecl tNat, .cdecl tNat]
      (tAdd (.bvar 1) (NatLitArith.succE (.bvar 0)))
      (NatLitArith.succE (tAdd (.bvar 1) (.bvar 0))) tNat = false := by
  cases pg
  all_goals
    rw [badAddEnv, Env.foldl_extend_empty]; decide +kernel

/-- With the operations it admits, the checker refuses `Nat.add 2 3 ≡ 5` under the wrong
`Nat.add`. -/
theorem badAdd_lit_refused (pg : ProjGuardPolicy) :
    check true pg badAddEnv (blockEqns natDecl false)
      (arithAdmit true pg badAddEnv (blockEqns natDecl false) 0 .safe 24) 0 .safe 24 []
      (tAdd (litE 2) (litE 3)) (litE 5) tNat = false := by
  rw [badAdd_not_admitted pg]
  cases pg
  all_goals
    rw [badAddEnv, Env.foldl_extend_empty]; decide +kernel

theorem badAdd_lit_checked (pg : ProjGuardPolicy) :
    check true pg badAddEnv (blockEqns natDecl false) [] 0 .safe 24 [] (tAdd (litE 2) (litE 3))
      (litE 2)
      tNat = true := by
  cases pg
  all_goals
    rw [badAddEnv, Env.foldl_extend_empty]; decide +kernel

/-- What the wrong `Nat.add` does compute: `Nat.add 2 3 ≡ 2`, by unfolding. -/
theorem badAdd_lit_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg badAddEnv natEqs 0 .safe [] (tAdd (litE 2) (litE 3)) (litE 2) tNat :=
  check_sound natEqs_of_mem nil_ops (badAdd_lit_checked pg)

/-! ### Every operation

The Prelude's operations, defined by `Nat.rec` over `Nat` and `Bool`, are admitted to arithmetic
together: each family of claims (`NatLitArith.recClaims` through `Nat.pred`, `Nat.add` and
`Nat.mul`; `NatLitArith.cmpClaims`) is met by a definition. -/

/-- A declaration whose signature and value are closed. -/
def closedInfoB (ci : ConstInfo) : Bool :=
  decide (ci.type.ClosedN 0) &&
    match ci.deltaValue? with
    | some v => decide (v.ClosedN 0)
    | none => true

/-- Declarations with closed signatures and values keep an environment closed. -/
theorem envClosed_foldl {E : Env} {eqs : Equation → Prop} (h : EnvClosed E eqs) :
    ∀ cis : List ConstInfo, cis.all closedInfoB = true → EnvClosed (cis.foldl Env.extend E) eqs
  | [], _ => h
  | ci :: cis, hc => by
    simp only [List.all_cons, Bool.and_eq_true, closedInfoB, decide_eq_true_eq] at hc
    refine envClosed_foldl (h.extend hc.1.1 fun v hv => ?_) cis hc.2
    have := hc.1.2
    rw [hv] at this
    exact of_decide_eq_true this

/-- `Nat.rec.{1} m z s t`. -/
def natRec (m z s t : Expr) : Expr :=
  ((((Expr.const (recName natName) [.succ .zero]).app m).app z).app s).app t

/-- `fun x => Nat.rec (fun _ => Nat) 0 (fun n _ => n) x`. -/
def predVal : Expr := .lam tNat (natRec motive (litE 0) (.lam tNat (.lam tNat (.bvar 1))) (.bvar 0))

/-- `fun x y => Nat.rec (fun _ => Nat) x (fun _ ih => Nat.pred ih) y`. -/
def subVal : Expr :=
  .lam tNat (.lam tNat
    (natRec motive (.bvar 1) (.lam tNat (.lam tNat (.app (.const `Nat.pred []) (.bvar 0))))
      (.bvar 0)))

/-- `fun x y => Nat.rec (fun _ => Nat) 0 (fun _ ih => Nat.add ih x) y`. -/
def mulVal : Expr :=
  .lam tNat (.lam tNat
    (natRec motive (litE 0) (.lam tNat (.lam tNat (tAdd (.bvar 0) (.bvar 3)))) (.bvar 0)))

/-- `fun x y => Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul ih x) y`. -/
def powVal : Expr :=
  .lam tNat (.lam tNat
    (natRec motive (litE 1) (.lam tNat (.lam tNat (app2 `Nat.mul (.bvar 0) (.bvar 3))))
      (.bvar 0)))

/-- `fun x y => Nat.rec (fun _ => Nat → Nat) (fun a => a) (fun _ ih a => ih (Nat.mul 2 a)) y x`. -/
def shiftLeftVal : Expr :=
  .lam tNat (.lam tNat (.app
    (natRec (.lam tNat (.forallE tNat tNat)) (.lam tNat (.bvar 0))
      (.lam tNat (.lam (.forallE tNat tNat)
        (.lam tNat (.app (.bvar 1) (app2 `Nat.mul (litE 2) (.bvar 0))))))
      (.bvar 0))
    (.bvar 1)))

/-- The successor case of a comparison by cases on both arguments:
`fun _ ih y => Nat.rec (fun _ => Bool) false (fun m _ => ih m) y`. -/
def cmpSucc : Expr :=
  .lam tNat (.lam (.forallE tNat tB) (.lam tNat
    (natRec (.lam tNat tB) (.const `Bool.false [])
      (.lam tNat (.lam tB (.app (.bvar 3) (.bvar 1)))) (.bvar 0))))

/-- `fun x y => Nat.rec (fun _ => Nat → Bool) z cmpSucc x y`. -/
def cmpVal (z : Expr) : Expr :=
  .lam tNat (.lam tNat
    (.app (natRec (.lam tNat (.forallE tNat tB)) z cmpSucc (.bvar 1)) (.bvar 0)))

/-- `Nat.beq`: at `0`, `fun y => Nat.rec (fun _ => Bool) true (fun _ _ => false) y`. -/
def beqVal : Expr :=
  cmpVal (.lam tNat (natRec (.lam tNat tB) (.const `Bool.true [])
    (.lam tNat (.lam tB (.const `Bool.false []))) (.bvar 0)))

/-- `Nat.ble`: at `0`, `fun _ => true`. -/
def bleVal : Expr := cmpVal (.lam tNat (.const `Bool.true []))

/-- The operations' definitions, and `Nat.pred`. -/
def opInfos : List ConstInfo :=
  [.defnInfo `Nat.pred 0 (.forallE tNat tNat) predVal .safe, addInfo,
    .defnInfo `Nat.sub 0 (NatLitArith.binTy tNat) subVal .safe,
    .defnInfo `Nat.mul 0 (NatLitArith.binTy tNat) mulVal .safe,
    .defnInfo `Nat.pow 0 (NatLitArith.binTy tNat) powVal .safe,
    .defnInfo `Nat.shiftLeft 0 (NatLitArith.binTy tNat) shiftLeftVal .safe,
    .defnInfo `Nat.beq 0 (NatLitArith.binTy tB) beqVal .safe,
    .defnInfo `Nat.ble 0 (NatLitArith.binTy tB) bleVal .safe]

/-- `Nat`, `Bool` and the operations. -/
def opsEnv : Env :=
  (blockInfos natDecl false ++ (blockInfos boolDecl false ++ opInfos)).foldl Env.extend Env.empty

theorem opsEnv_closed : EnvClosed opsEnv natEqs := by
  rw [opsEnv, List.foldl_append]
  exact envClosed_foldl
    (TypedEnvExt.step (.refl _) (admit_nat true .strictNeverZero {})).envClosed_of_empty _
    (by decide +kernel)

/-- **Every operation is admitted to arithmetic**, at fuel 40. -/
theorem ops_admitted (pg : ProjGuardPolicy) :
    arithAdmit true pg opsEnv (blockEqns natDecl false) 0 .safe 40 = NatOp.all := by
  cases pg
  all_goals
    rw [opsEnv, Env.foldl_extend_empty]; decide +kernel

/-- The literal families of every operation in `opsEnv`. -/
theorem ops_family (pg : ProjGuardPolicy) :
    ∀ op ∈ NatOp.all, op.Family true pg opsEnv natEqs 0 .safe := by
  rw [← ops_admitted pg]
  exact arithAdmit_sound opsEnv_closed natEqs_of_mem

theorem ops_checked (pg : ProjGuardPolicy) :
    check true pg opsEnv (blockEqns natDecl false) NatOp.all 0 .safe 3 []
        (app2 `Nat.pow (litE 2) (litE 100)) (litE (2 ^ 100)) tNat = true ∧
      check true pg opsEnv (blockEqns natDecl false) NatOp.all 0 .safe 3 []
        (app2 `Nat.sub (litE 3) (litE 5)) (litE 0) tNat = true ∧
      check true pg opsEnv (blockEqns natDecl false) NatOp.all 0 .safe 3 []
        (app2 `Nat.shiftLeft (litE 1) (litE 64)) (litE (2 ^ 64)) tNat = true ∧
      check true pg opsEnv (blockEqns natDecl false) NatOp.all 0 .safe 3 []
        (app2 `Nat.beq (litE 7) (litE 7)) (.const `Bool.true []) tB = true ∧
      check true pg opsEnv (blockEqns natDecl false) NatOp.all 0 .safe 3 []
        (app2 `Nat.ble (litE 7) (litE 3)) (.const `Bool.false []) tB = true := by
  cases pg
  all_goals
    rw [opsEnv, Env.foldl_extend_empty]; decide +kernel

/-- **Every operation computes**: `2 ^ 100`, `3 - 5 = 0`, `1 <<< 64 = 2 ^ 64`, `7 == 7` and
`7 ≤ 3` false, each at fuel 3. -/
theorem ops_typed (pg : ProjGuardPolicy) :
    TypedDefEq true pg opsEnv natEqs 0 .safe [] (app2 `Nat.pow (litE 2) (litE 100))
        (litE (2 ^ 100)) tNat ∧
      TypedDefEq true pg opsEnv natEqs 0 .safe [] (app2 `Nat.sub (litE 3) (litE 5)) (litE 0)
        tNat ∧
      TypedDefEq true pg opsEnv natEqs 0 .safe [] (app2 `Nat.shiftLeft (litE 1) (litE 64))
        (litE (2 ^ 64)) tNat ∧
      TypedDefEq true pg opsEnv natEqs 0 .safe [] (app2 `Nat.beq (litE 7) (litE 7))
        (.const `Bool.true []) tB ∧
      TypedDefEq true pg opsEnv natEqs 0 .safe [] (app2 `Nat.ble (litE 7) (litE 3))
        (.const `Bool.false []) tB :=
  have h := ops_checked pg
  ⟨check_sound natEqs_of_mem (ops_family pg) h.1,
    check_sound natEqs_of_mem (ops_family pg) h.2.1,
    check_sound natEqs_of_mem (ops_family pg) h.2.2.1,
    check_sound natEqs_of_mem (ops_family pg) h.2.2.2.1,
    check_sound natEqs_of_mem (ops_family pg) h.2.2.2.2⟩

/-! ### Equations by head

An equation is held under the head constant of its left side under its abstractions: `Nat`'s two
computation rules under `Nat.rec` and none under `Nat`, the quotient's rule under `Quot.lift` and
none under `Quot.mk`, and a structure's η rule, whose left side is a variable there, under none. -/

theorem nat_eqsFor : (eqsFor (recName natName) (blockEqns natDecl false)).length = 2 ∧
    (eqsFor natName (blockEqns natDecl false)).length = 0 := by decide +kernel

theorem quot_eqsFor : (eqsFor quotLiftName [quotEqn]).length = 1 ∧
    (eqsFor quotMkName [quotEqn]).length = 0 := by decide +kernel

theorem pt_eqs_heads :
    (blockEqns ptDecl false).map (fun df => (headConst (stripLams df.lhs).2).isSome) =
      [true, false] := by decide +kernel

end Mettapedia.Languages.Lean.Spec.CheckControls
