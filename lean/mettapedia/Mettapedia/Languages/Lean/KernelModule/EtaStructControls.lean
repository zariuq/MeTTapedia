module

public import Mettapedia.Languages.Lean.KernelModule.DerivationControls
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
meta import Mettapedia.Languages.Lean.KernelModule.Source

/-!
# Structure eta controls in the written kernel

Structure eta applies when one side is a constructor application of a
non-recursive, zero-index structure and the other side is not already
headed by that constructor; the expansion compares against the
constructor application structurally (`cong`), preventing any self-loop
when two constructor applications disagree.

* `Returns.etaStructJ_same_head`: any derived `chk.etaStructJ` call on
  two terms sharing a head constant returns `res.no` even at zero fuel.
* Positive control (`Controls.etaStructL_proj_vs_ctor`,
  `Controls.synth_proj_vs_ctor`, `Controls.synth_ctor_vs_proj`,
  `Controls.typedDefEq_proj_vs_ctor`): a genuine projection of type `Pt`
  (`(b : BoxPt).BoxPt.0`) compares equal to `Pt.mk ((b.BoxPt.0).Pt.0)`
  in both orientations and produces a `TypedDefEq` witness via
  `run_sound`.
* Two constructor negatives (`Controls.etaStructJ_same_ctor_neg1`,
  `Controls.run_same_ctor_neg1`, `Controls.etaStructJ_nested_ctor_neg2`,
  `Controls.run_nested_ctor_neg2`): flat (`Pt.mk false` vs `Pt.mk true`)
  and nested (`BoxPt.mk (Pt.mk false)` vs `BoxPt.mk (Pt.mk true)`)
  structure-constructor mismatches decline immediately in `etaStructJ`
  for arbitrary `rec` (including `fun _ => .out`) and return `.no` from
  `run` without looping.
* Non-constructor negative (`Controls.run_proj_vs_ctor_mismatch`):
  `b.BoxPt.0` vs `Pt.mk true` exercises `etaStructL`'s `cong` comparison
  and returns `.no` cleanly.
* Source-rule derivation (`Controls.same_ctor_etaStructL4_no`): derives
  `res.no` directly from the written `"ETASTRUCTL-4-SOME"` and
  `"ETASTRUCTL-5-F"` rows with empty host facts and zero `chk.run`
  premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Block

namespace Returns

variable {h : Host} {facts : Facts} {k f g a b w : KVal} {K : Setting}
  {fuel : ℕ} {Γ : List LocalDecl}

theorem etaStructL_result
    (answer : Returns facts "chk.etaStructL" [k,f,g,a,b] w)
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some K) (depth : Read.num f = some fuel)
    (context : Read.ctx h g = some Γ) {A B : Expr}
    (left : Read.expr h a = some A) (right : Read.expr h b = some B) :
    Read.res (Read.expr h) w = some
      (etaStructL K.ext K.pg K.E K.U K.safety (Conv.runK K fuel) Γ A B) := by
  have observed := answer.sound host
  rw [Eta.Heads.chkEtaStructL (S := specs h) (h := h) (F := formers h)] at observed
  exact observed K fuel Γ A B setting depth context left right

theorem etaStructJ_result
    (answer : Returns facts "chk.etaStructJ" [k,f,g,a,b] w)
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some K) (depth : Read.num f = some fuel)
    (context : Read.ctx h g = some Γ) {A B : Expr}
    (left : Read.expr h a = some A) (right : Read.expr h b = some B) :
    Read.res (Read.expr h) w = some
      (etaStructJ K.ext K.pg K.E K.U K.safety (Conv.runK K fuel) Γ A B) := by
  have observed := answer.sound host
  rw [Eta.Heads.chkEtaStructJ (S := specs h) (h := h) (F := formers h)] at observed
  exact observed K fuel Γ A B setting depth context left right

/-- Two terms sharing a head constant always decline in `chk.etaStructJ`,
even at zero premise fuel. -/
theorem etaStructJ_same_head
    (answer : Returns facts "chk.etaStructJ" [k,f,g,a,b] w)
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some K) (depth : Read.num f = some fuel)
    (context : Read.ctx h g = some Γ) {A B : Expr} {cn : Lean.Name}
    {ls₁ ls₂ : List Lean4Lean.VLevel} {args₁ args₂ : List Expr}
    (left : Read.expr h a = some A) (right : Read.expr h b = some B)
    (h₁ : spine A [] = (.const cn ls₁, args₁))
    (h₂ : spine B [] = (.const cn ls₂, args₂)) :
    w = .atom "res.no" := by
  apply (Read.res_eq_some_no (rd := Read.expr h)).mp
  rw [answer.etaStructJ_result host setting depth context left right,
    Check.etaStructJ_same_head _ _ _ _ _ _ _ h₁ h₂]

end Returns

namespace Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- A second one-field structure `BoxPt` holding a `Pt`, so projecting from a
`BoxPt` yields a non-constructor expression of type `Pt`. -/
def boxPtDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `BoxPt, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`BoxPt.mk, [],
                [⟨.const `Pt [], .const `Pt [], .succ .zero, .nonrecursive⟩], []⟩] }]

def boxPtEnv : Env := (blockInfos boxPtDecl false).foldl Env.extend ptEnv

theorem boxPtEnv_eq :
    boxPtEnv = Env.ofInfos
      (blockInfos boolDecl false ++ (blockInfos ptDecl false ++ blockInfos boxPtDecl false)) := by
  rw [boxPtEnv, ptEnv, boolEnv, ← List.foldl_append, ← List.foldl_append, Env.foldl_extend_empty]

def ctxBox : List LocalDecl := [.cdecl (.const `BoxPt [])]

/-- A projection expression `(#0 : BoxPt).BoxPt.0` of type `Pt`. -/
def projPt : Expr := .proj `BoxPt 0 (.bvar 0)

/-- The constructor application `Pt.mk ((#0.BoxPt.0).Pt.0)`. -/
def mkProjPt : Expr := .app (.const `Pt.mk []) (.proj `Pt 0 projPt)

def ptFalse : Expr := .app (.const `Pt.mk []) (.const `Bool.false [])
def ptTrue : Expr := .app (.const `Pt.mk []) (.const `Bool.true [])
def boxPtFalse : Expr := .app (.const `BoxPt.mk []) ptFalse
def boxPtTrue : Expr := .app (.const `BoxPt.mk []) ptTrue

/-- Positive control: `etaStructL` accepts a genuine projection against a
constructor application. -/
theorem etaStructL_proj_vs_ctor :
    etaStructL true .strictNeverZero boxPtEnv 0 .safe
      (run true .strictNeverZero boxPtEnv [] [] 0 .safe 24)
      ctxBox projPt mkProjPt = .ok (.const `Pt []) := by
  rw [boxPtEnv_eq]; rfl

/-- Positive control: full `synth` accepts a genuine projection against a
constructor application. -/
theorem synth_proj_vs_ctor :
    synth true .strictNeverZero boxPtEnv [] [] 0 .safe 24
      ctxBox projPt mkProjPt = some (.const `Pt []) := by
  rw [boxPtEnv_eq]; rfl

/-- Positive control (reversed orientation): full `synth` accepts a constructor
application against a genuine projection via `etaStructJ`. -/
theorem synth_ctor_vs_proj :
    synth true .strictNeverZero boxPtEnv [] [] 0 .safe 24
      ctxBox mkProjPt projPt = some (.const `Pt []) := by
  rw [boxPtEnv_eq]; rfl

/-- Soundness witness for the genuine projection-vs-constructor eta comparison. -/
theorem typedDefEq_proj_vs_ctor :
    TypedDefEq true .strictNeverZero boxPtEnv (fun _ => False) 0 .safe
      ctxBox projPt mkProjPt (.const `Pt []) := by
  have h := run_sound (ext := true) (pg := .strictNeverZero) (E := boxPtEnv)
    (eqs := fun _ => False) (eqL := []) (arithL := []) (U := 0) (safety := .safe)
    (fun _ h => nomatch h) (fun _ h => nomatch h) 24 (.synth ctxBox projPt mkProjPt)
    (.const `Pt [])
  have hr : run true .strictNeverZero boxPtEnv [] [] 0 .safe 24
      (.synth ctxBox projPt mkProjPt) = .ok (.const `Pt []) := by
    rw [boxPtEnv_eq]; rfl
  exact h hr

/-- Constructor negative 1 (etaStructJ): two `Pt.mk` applications decline
immediately for arbitrary `rec` (including `fun _ => .out`), with zero
recursive calls. -/
theorem etaStructJ_same_ctor_neg1 (rec : Task → Res Expr) :
    etaStructJ true .strictNeverZero boxPtEnv 0 .safe rec [] ptFalse ptTrue = .no :=
  Check.etaStructJ_same_head true .strictNeverZero boxPtEnv 0 .safe rec []
    (cn := `Pt.mk) (ls₁ := []) (ls₂ := [])
    (args₁ := [.const `Bool.false []]) (args₂ := [.const `Bool.true []]) rfl rfl

/-- Constructor negative 1 (full search): `Pt.mk false` vs `Pt.mk true`
returns `.no` cleanly without exhausting fuel or looping. -/
theorem run_same_ctor_neg1 :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe 8
      (.synth [] ptFalse ptTrue) = .no := by
  rw [boxPtEnv_eq]; rfl

/-- Constructor negative 1 lifts to all fuels `≥ 8` by `run_no_mono`. -/
theorem run_same_ctor_neg1_ge {f : Nat} (hf : 8 ≤ f) :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe f
      (.synth [] ptFalse ptTrue) = .no :=
  run_no_mono hf run_same_ctor_neg1

/-- Constructor negative 2 (etaStructJ): two nested `BoxPt.mk` applications
decline immediately for arbitrary `rec`, with zero recursive calls. -/
theorem etaStructJ_nested_ctor_neg2 (rec : Task → Res Expr) :
    etaStructJ true .strictNeverZero boxPtEnv 0 .safe rec [] boxPtFalse boxPtTrue = .no :=
  Check.etaStructJ_same_head true .strictNeverZero boxPtEnv 0 .safe rec []
    (cn := `BoxPt.mk) (ls₁ := []) (ls₂ := [])
    (args₁ := [ptFalse]) (args₂ := [ptTrue]) rfl rfl

/-- Constructor negative 2 (full search): `BoxPt.mk (Pt.mk false)` vs
`BoxPt.mk (Pt.mk true)` returns `.no` cleanly across both structure layers. -/
theorem run_nested_ctor_neg2 :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe 12
      (.synth [] boxPtFalse boxPtTrue) = .no := by
  rw [boxPtEnv_eq]; rfl

/-- Constructor negative 2 lifts to all fuels `≥ 12` by `run_no_mono`. -/
theorem run_nested_ctor_neg2_ge {f : Nat} (hf : 12 ≤ f) :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe f
      (.synth [] boxPtFalse boxPtTrue) = .no :=
  run_no_mono hf run_nested_ctor_neg2

/-- Non-constructor vs constructor negative: `b.BoxPt.0` vs `Pt.mk true`
exercises `etaStructL`'s `cong` comparison and returns `.no` cleanly. -/
theorem run_proj_vs_ctor_mismatch :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe 24
      (.synth ctxBox projPt ptTrue) = .no := by
  rw [boxPtEnv_eq]; rfl

/-- Non-constructor vs constructor negative lifts to all fuels `≥ 24`. -/
theorem run_proj_vs_ctor_mismatch_ge {f : Nat} (hf : 24 ≤ f) :
    run true .strictNeverZero boxPtEnv [] [] 0 .safe f
      (.synth ctxBox projPt ptTrue) = .no :=
  run_no_mono hf run_proj_vs_ctor_mismatch

private theorem nat_eq_two_three :
    Der (mkApp "nat.eq" [unary 2, unary 3]) (atom "bool.f") := by
  use_kernel_row "NAT-EQ-LT" [unary 2, unary 3]
    ⟨mkApp "nat.eq" [.var 0, .var 1],
     [.call (mkApp "nat.cmp" [.var 0, .var 1]) (atom "cmp.lt")], atom "bool.f"⟩
  use_kernel_row "NAT-CMP-SS" [unary 1, unary 2, atom "cmp.lt"]
    ⟨mkApp "nat.cmp" [mkApp "nat.s" [.var 0], mkApp "nat.s" [.var 1]],
     [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2)], .var 2⟩
  use_kernel_row "NAT-CMP-SS" [unary 0, unary 1, atom "cmp.lt"]
    ⟨mkApp "nat.cmp" [mkApp "nat.s" [.var 0], mkApp "nat.s" [.var 1]],
     [.call (mkApp "nat.cmp" [.var 0, .var 1]) (.var 2)], .var 2⟩
  use_kernel_row "NAT-CMP-ZS" [unary 0]
    ⟨mkApp "nat.cmp" [atom "nat.z", mkApp "nat.s" [.var 0]], [], atom "cmp.lt"⟩

private theorem and_t (b : T) :
    Der (mkApp "bool.and" [atom "bool.t", b]) b := by
  use_kernel_row "AND-T" [b] ⟨mkApp "bool.and" [atom "bool.t", .var 0], [], .var 0⟩

private theorem not_t : Der (mkApp "bool.not" [atom "bool.t"]) (atom "bool.f") := by
  use_kernel_row "NOT-T" [] ⟨mkApp "bool.not" [atom "bool.t"], [], atom "bool.f"⟩

private theorem not_f : Der (mkApp "bool.not" [atom "bool.f"]) (atom "bool.t") := by
  use_kernel_row "NOT-F" [] ⟨mkApp "bool.not" [atom "bool.f"], [], atom "bool.t"⟩

private theorem name_eq_nn :
    Der (mkApp "name.eq" [atom "nm.nil", atom "nm.nil"]) (atom "bool.t") := by
  use_kernel_row "NAME-EQ-NN" [] ⟨mkApp "name.eq" [atom "nm.nil", atom "nm.nil"], [], atom "bool.t"⟩

private theorem es_len_nil :
    Der (mkApp "es.len" [atom "es.nil"]) (atom "nat.z") := by
  use_kernel_row "ES-LEN-NIL" [] ⟨mkApp "es.len" [atom "es.nil"], [], atom "nat.z"⟩

private theorem nat_le_z (n : T) :
    Der (mkApp "nat.le" [atom "nat.z", n]) (atom "bool.t") := by
  use_kernel_row "NAT-LE-Z" [n] ⟨mkApp "nat.le" [atom "nat.z", .var 0], [], atom "bool.t"⟩

private theorem tag_const (cn ls : T) :
    Der (mkApp "e.tag" [mkApp "e.const" [cn, ls]]) (unary 2) := by
  use_kernel_row "E-TAG-CONST" [cn, ls] ⟨mkApp "e.tag" [mkApp "e.const" [.var 0, .var 1]], [], unary 2⟩

private theorem tag_app (f a : T) :
    Der (mkApp "e.tag" [mkApp "e.app" [f, a]]) (unary 3) := by
  use_kernel_row "E-TAG-APP" [f, a] ⟨mkApp "e.tag" [mkApp "e.app" [.var 0, .var 1]], [], unary 3⟩

private theorem e_is_step (n e m r : T)
    (ht : Der (mkApp "e.tag" [e]) m) (heq : Der (mkApp "nat.eq" [m, n]) r) :
    Der (mkApp "e.is" [n, e]) r := by
  use_kernel_row "E-IS" [n, e, m, r]
    ⟨mkApp "e.is" [.var 0, .var 1],
     [.call (mkApp "e.tag" [.var 1]) (.var 2),
      .call (mkApp "nat.eq" [.var 2, .var 0]) (.var 3)], .var 3⟩
  exact ⟨ht, heq⟩

private theorem e_spine_step (e acc b r : T)
    (hi : Der (mkApp "e.is" [unary 3, e]) b)
    (hk : Der (mkApp "e.spine.k" [b, e, acc]) r) :
    Der (mkApp "e.spine" [e, acc]) r := by
  use_kernel_row "E-SPINE" [e, acc, b, r]
    ⟨mkApp "e.spine" [.var 0, .var 1],
     [.call (mkApp "e.is" [unary 3, .var 0]) (.var 2),
      .call (mkApp "e.spine.k" [.var 2, .var 0, .var 1]) (.var 3)], .var 3⟩
  exact ⟨hi, hk⟩

private theorem e_spine_k_app (f a acc r : T)
    (hs : Der (mkApp "e.spine" [f, mkApp "es.cons" [a, acc]]) r) :
    Der (mkApp "e.spine.k" [atom "bool.t", mkApp "e.app" [f, a], acc]) r := by
  use_kernel_row "E-SPINE-K-APP" [f, a, acc, r]
    ⟨mkApp "e.spine.k" [atom "bool.t", mkApp "e.app" [.var 0, .var 1], .var 2],
     [.call (mkApp "e.spine" [.var 0, mkApp "es.cons" [.var 1, .var 2]]) (.var 3)], .var 3⟩
  exact hs

private theorem e_spine_k_other (e acc : T) :
    Der (mkApp "e.spine.k" [atom "bool.f", e, acc]) (mkApp "pr.mk" [e, acc]) := by
  use_kernel_row "E-SPINE-K-OTHER" [e, acc]
    ⟨mkApp "e.spine.k" [atom "bool.f", .var 0, .var 1], [], mkApp "pr.mk" [.var 0, .var 1]⟩

private theorem ctorFor_same_t (c2 ls c r : T) (heq : Der (mkApp "name.eq" [c2, c]) r) :
    Der (mkApp "chk.ctorFor.same" [atom "bool.t", mkApp "e.const" [c2, ls], c]) r := by
  use_kernel_row "CTORFOR-SAME-T" [c2, ls, c, r]
    ⟨mkApp "chk.ctorFor.same" [atom "bool.t", mkApp "e.const" [.var 0, .var 1], .var 2],
     [.call (mkApp "name.eq" [.var 0, .var 2]) (.var 3)], .var 3⟩
  exact heq

private theorem etaStructL5_f (k f g e c tn ls args sr : T) :
    Der (mkApp "chk.etaStructL.5" [atom "bool.f", k, f, g, e, c, tn, ls, args, sr])
      (atom "res.no") := by
  use_kernel_row "ETASTRUCTL-5-F" [k, f, g, e, c, tn, ls, args, sr]
    ⟨mkApp "chk.etaStructL.5"
      [atom "bool.f", .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8],
     [], atom "res.no"⟩

private theorem spine_app_const (cn ls arg : T) :
    Der (mkApp "e.spine" [mkApp "e.app" [mkApp "e.const" [cn, ls], arg], atom "es.nil"])
      (mkApp "pr.mk" [mkApp "e.const" [cn, ls], mkApp "es.cons" [arg, atom "es.nil"]]) :=
  e_spine_step _ _ (atom "bool.t") _
    (e_is_step _ _ _ _ (tag_app _ _) (nat_eq_same 3))
    (e_spine_k_app _ _ _ _
      (e_spine_step _ _ (atom "bool.f") _
        (e_is_step _ _ _ _ (tag_const cn ls) nat_eq_two_three)
        (e_spine_k_other _ _)))

def levelsOf : List T → T
  | [] => atom "lvs.nil"
  | x :: xs => mkApp "lvs.cons" [x, levelsOf xs]

private theorem levelsLength (us : List T) :
    Der (mkApp "lvs.len" [levelsOf us]) (unary us.length) := by
  induction us with
  | nil =>
    use_kernel_row "LVS-LEN-NIL" []
      ⟨mkApp "lvs.len" [atom "lvs.nil"], [], atom "nat.z"⟩
  | cons u us ih =>
    use_kernel_row "LVS-LEN-CONS" [u, levelsOf us, unary us.length]
      ⟨mkApp "lvs.len" [mkApp "lvs.cons" [.var 0, .var 1]],
       [.call (mkApp "lvs.len" [.var 1]) (.var 2)], mkApp "nat.s" [.var 2]⟩
    exact ih

/-- Direct source derivation from `"ETASTRUCTL-4-SOME"` and `"ETASTRUCTL-5-F"`:
when `e` is already an application of the same constructor `nm.nil`, structure
eta derives `res.no` directly at zero fuel with empty host facts and zero
`chk.run` premises. -/
theorem same_ctor_etaStructL4_no (us : List T)
    (ctorU nF former lev fields result pg en eqL ar u sf f g arg c tn : T) :
    let indU := unary us.length
    let ls := levelsOf us
    let cn := atom "nm.nil"
    let e := mkApp "e.app" [mkApp "e.const" [cn, ls], arg]
    let sr := mkApp "sr.mk" [indU, atom "nat.z", atom "nat.z", atom "bool.f", cn, ctorU, nF, former, lev, fields, result]
    let k := mkApp "kx" [atom "bool.t", pg, en, eqL, ar, u, sf]
    Der (mkApp "chk.etaStructL.4" [mkApp "opt.some" [sr], k, f, g, e, c, tn, cn, ls, atom "es.nil"])
      (atom "res.no") := by
  intro indU ls cn e sr k
  use_kernel_row "ETASTRUCTL-4-SOME"
    [indU, atom "nat.z", atom "nat.z", atom "bool.f", cn, ctorU, nF, former, lev, fields, result,
     atom "bool.t", pg, en, eqL, ar, u, sf, f, g, e, c, tn, cn, ls, atom "es.nil",
     atom "bool.t", atom "bool.t", atom "bool.t", atom "nat.z", atom "bool.t",
     mkApp "e.const" [cn, ls], mkApp "es.cons" [arg, atom "es.nil"],
     atom "bool.t", atom "bool.t", atom "bool.f",
     atom "bool.t", atom "bool.t", atom "bool.t", atom "bool.t",
     indU, atom "bool.t", atom "bool.t", atom "bool.f", atom "res.no"]
    ⟨mkApp "chk.etaStructL.4"
      [mkApp "opt.some" [mkApp "sr.mk" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]],
       mkApp "kx" [.var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17],
       .var 18, .var 19, .var 20, .var 21, .var 22, .var 23, .var 24, .var 25],
     [.call (mkApp "name.eq" [.var 23, .var 4]) (.var 26),
      .call (mkApp "nat.eq" [.var 2, atom "nat.z"]) (.var 27),
      .call (mkApp "bool.not" [.var 3]) (.var 28),
      .call (mkApp "es.len" [.var 25]) (.var 29),
      .call (mkApp "nat.le" [.var 1, .var 29]) (.var 30),
      .call (mkApp "e.spine" [.var 20, atom "es.nil"]) (mkApp "pr.mk" [.var 31, .var 32]),
      .call (mkApp "e.is" [unary 2, .var 31]) (.var 33),
      .call (mkApp "chk.ctorFor.same" [.var 33, .var 31, .var 23]) (.var 34),
      .call (mkApp "bool.not" [.var 34]) (.var 35),
      .call (mkApp "bool.and" [.var 11, .var 26]) (.var 36),
      .call (mkApp "bool.and" [.var 36, .var 27]) (.var 37),
      .call (mkApp "bool.and" [.var 37, .var 28]) (.var 38),
      .call (mkApp "bool.and" [.var 38, .var 30]) (.var 39),
      .call (mkApp "lvs.len" [.var 24]) (.var 40),
      .call (mkApp "nat.eq" [.var 40, .var 0]) (.var 41),
      .call (mkApp "bool.and" [.var 39, .var 41]) (.var 42),
      .call (mkApp "bool.and" [.var 42, .var 35]) (.var 43),
      .call (mkApp "chk.etaStructL.5" [.var 43,
        mkApp "kx" [.var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17],
        .var 18, .var 19, .var 20, .var 21, .var 22, .var 24, .var 25,
        mkApp "sr.mk" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]]) (.var 44)],
     .var 44⟩
  exact ⟨name_eq_nn, nat_eq_same 0, not_f, es_len_nil, nat_le_z _,
    spine_app_const cn ls arg,
    e_is_step _ _ _ _ (tag_const cn ls) (nat_eq_same 2),
    ctorFor_same_t cn ls cn _ name_eq_nn,
    not_t, and_t _, and_t _, and_t _, and_t _, levelsLength us, nat_eq_same us.length,
    and_t _, and_t _,
    etaStructL5_f k f g e c tn ls (atom "es.nil") sr⟩

end Controls

#print axioms Returns.etaStructJ_same_head
#print axioms Controls.etaStructL_proj_vs_ctor
#print axioms Controls.synth_proj_vs_ctor
#print axioms Controls.synth_ctor_vs_proj
#print axioms Controls.typedDefEq_proj_vs_ctor
#print axioms Controls.etaStructJ_same_ctor_neg1
#print axioms Controls.run_same_ctor_neg1_ge
#print axioms Controls.etaStructJ_nested_ctor_neg2
#print axioms Controls.run_nested_ctor_neg2_ge
#print axioms Controls.run_proj_vs_ctor_mismatch_ge
#print axioms Controls.same_ctor_etaStructL4_no

end Mettapedia.Languages.Lean.KernelModule
