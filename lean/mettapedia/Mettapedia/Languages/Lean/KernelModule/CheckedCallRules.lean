module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCalls
public import Mettapedia.Languages.Lean.KernelModule.ContextPrefix
public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Extension
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands

/-! # The rules for checked comparisons, read from the authored extension -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check hiding spine
open NatLitArith (NatOp)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/examples/CheckedCalls.module"
end

namespace CheckedCalls

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Decl
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

def additions? (entry : ParametricAssembly.Entry ParametricDeclarations.Batch) :
    Option (List RewriteRule) :=
  match entry with
  | ⟨["Comparisons"], [(⟨1,[]⟩,.imported "../module/LeanKernel.module" "Standalone"),
      (⟨0,[1]⟩,.own [.extend b])],[]⟩ =>
    ParametricBodies.rewrites? b.rules
  | _ => none

theorem read : (additions? CheckedCalls.module).isSome = true := by decide +kernel

def additions : List RewriteRule := (additions? CheckedCalls.module).getD []

theorem length : additions.length = 25 := by decide +kernel

def site (i : Fin 25) : RewriteRule := additions.get (i.cast length.symm)

/-- The complete presentation appends the checked comparison rules,
preserving every original computation and its premise order. -/
theorem projected (prior : List RewriteRule) :
    ParametricBodies.projected? [(("../module/LeanKernel.module", "Standalone"), prior)]
      CheckedCalls.source = some (prior ++ additions) := by
  apply (ParametricBodies.projected_iff _ _ _).mpr
  refine ⟨CheckedCalls.module, [prior, additions],
    ParametricDeclarations.selected_exact _ _, ?_, by simp⟩
  refine .cons (.imported rfl) (.cons (.own rfl ?_) .nil)
  exact (ParametricBodies.rewrites_iff _ _).mp rfl

open KVal

/-- Formation of a comparison certificate after decoding the displayed
operands. In particular every cut explicitly carries its middle term. -/
def Formed (h : Host) : KVal → Prop
  | .app (.atom "ev.check") f => ∃ n, Read.num f = some n
  | .app (.app (.atom "ev.synth") f) g => ∃ n m, Read.num f = some n ∧ Read.num g = some m
  | .app (.app (.app (.atom "ev.step") f) d) u =>
    ∃ n δ ν, Read.num f = some n ∧ Read.bool d = some δ ∧ Read.bool u = some ν
  | .app (.atom "ev.symm") p => Formed h p
  | .app (.app (.app (.atom "ev.trans") v) p) q =>
    ∃ m, Read.expr h v = some m ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.app (.atom "ev.cast") a) u) p) q =>
    ∃ A l, Read.expr h a = some A ∧ Read.level u = some l ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.app (.atom "ev.app") a) b) p) q =>
    ∃ A B, Read.expr h a = some A ∧ Read.expr h b = some B ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.atom "ev.lam") u) p) q =>
    ∃ l, Read.level u = some l ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.app (.atom "ev.pi") u) v) p) q =>
    ∃ l m, Read.level u = some l ∧ Read.level v = some m ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.atom "ev.beta") t) p) q =>
    ∃ T, Read.expr h t = some T ∧ Formed h p ∧ Formed h q
  | .app (.app (.app (.atom "ev.eqn") c) ls) i =>
    ∃ C us j, Read.name h c = some C ∧ Read.levels ls = some us ∧ Read.nat i = some j
  | .app (.app (.app (.atom "ev.irrel") p) q) r => Formed h p ∧ Formed h q ∧ Formed h r
  | .app (.app (.app (.atom "ev.proj") a) f) p =>
    ∃ A n, Read.expr h a = some A ∧ Read.num f = some n ∧ Formed h p
  | .app (.app (.app (.atom "ev.field") f) p) q =>
    ∃ n, Read.num f = some n ∧ Formed h p ∧ Formed h q
  | .app (.app (.atom "ev.outer") s) p => ∃ Γ, Read.ctx h s = some Γ ∧ Formed h p
  | .app (.app (.app (.app (.app (.atom "ev.let") u) t) p) q) r =>
    ∃ l T, Read.level u = some l ∧ Read.expr h t = some T ∧ Formed h p ∧ Formed h q ∧ Formed h r
  | .app (.app (.app (.atom "ev.zeta") t) p) q =>
    ∃ T, Read.expr h t = some T ∧ Formed h p ∧ Formed h q
  | _ => False

def settled (h : Host) : HeadSpec
  | [k, f, g, t], out =>
    ∀ K F G T, Read.kx h k = some K → Read.num f = some F → Read.num g = some G →
      Read.task h t = some T →
      F ≤ G ∧ Conv.runK K F T ≠ .out ∧
      Read.res (Read.expr h) out = some (Conv.runK K G T)
  | _, _ => False

def comparison (h : Host) : HeadSpec
  | [k, g, a, b, t, p], out =>
    out = .atom "yes" ∧
    ∀ K Γ x y A, Read.kx h k = some K → Read.ctx h g = some Γ →
      Read.expr h a = some x → Read.expr h b = some y → Read.expr h t = some A →
      Formed h p → ∀ eqs : Equation → Prop, (∀ df ∈ K.eqL, eqs df) →
      (∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety) →
      TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A
  | _, _ => False

/-- Safe declarations can be admitted from their typed derivations at
the very same environment. No verdict of the bounded search is inferred. -/
def admission (h : Host) : HeadSpec
  | [ext, pg, e, eqL, ops, l, p, q, d], out =>
    out = .atom "yes" ∧
    ∀ x g E old ar u D, Read.bool ext = some x → Read.pg pg = some g →
      Read.env h e = some E → Read.eqns h eqL = some old → Read.ops ops = some ar →
      Read.level l = some u → Formed h p → Formed h q → Read.decl h d = some D →
      ∀ (eqs : Equation → Prop) (policy : AxiomPolicy), (∀ df ∈ old, eqs df) →
      (∀ U s, ∀ op ∈ ar, op.Family x g E eqs U s) →
      TypedDeclStep x g policy (E, eqs) (D.env E, D.eqs eqs)
  | _, _ => False

def selected (h : Host) : HeadSpec
  | [ds, i], out => ∀ es n, Read.eqns h ds = some es → Read.nat i = some n →
      ∃ d, es[n]? = some d ∧ Read.eqn h out = some d
  | _, _ => False

def initialContext : HeadSpec
  | [small, large], out => out = .atom "yes" ∧ ContextPrefix small large
  | _, _ => False

def meanings (h : Host) : Heads
  | "ctx.prefix" => initialContext
  | "eqns.get" => selected h
  | "settled" => settled h
  | "compare" => comparison h
  | "judge.safe" => admission h
  | name => specs h name

private theorem num_le {h : Host} {f g : KVal} {n m}
    (le : meanings h "num.le" [f,g] (.atom "bool.t"))
    (hf : Read.num f = some n) (hg : Read.num g = some m) : n ≤ m := by
  change specs h "num.le" _ _ at le
  rw [Data.Heads.numLe (S := specs h)] at le
  exact of_decide_eq_true (Option.some.inj (le n m hf hg)).symm

private theorem run_at {h : Host} {k f t value : KVal} {K n T}
    (answer : meanings h "chk.run" [k,f,t] value)
    (hk : Read.kx h k = some K) (hf : Read.num f = some n) (ht : Read.task h t = some T) :
    Read.res (Read.expr h) value = some (Conv.runK K n T) := by
  change specs h "chk.run" _ _ at answer
  rw [Conv.Heads.chkRun (S := specs h) (h := h) (F := formers h)] at answer
  exact answer K n T hk hf ht

private theorem at_larger {h : Host} {k f g t value : KVal}
    (le : meanings h "num.le" [f,g] (.atom "bool.t"))
    (answer : meanings h "chk.run" [k,f,t] value)
    (closed : Read.res (Read.expr h) value ≠ some .out) :
    settled h [k,f,g,t] value := by
  intro K F G T hk hf hg ht
  have result := run_at answer hk hf ht
  have final : Conv.runK K F T ≠ .out := fun e => closed (result.trans (congrArg some e))
  have hle := num_le le hf hg
  exact ⟨hle, final, result.trans (congrArg some (run_mono hle final).symm)⟩

private theorem settledValue (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 0) := by
  intro σ premise
  change (meanings h "num.le" [σ "f", σ "g"] (.atom "bool.t") ∧
    meanings h "chk.run" [σ "k", σ "f", σ "t"] (.app (.atom "res.ok") (σ "a")) ∧ True) at premise
  change settled h [σ "k", σ "f", σ "g", σ "t"] (.app (.atom "res.ok") (σ "a"))
  apply at_larger premise.1 premise.2.1
  simp [Read.res]

private theorem settledRefusal (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 1) := by
  intro σ premise
  change (meanings h "num.le" [σ "f", σ "g"] (.atom "bool.t") ∧
    meanings h "chk.run" [σ "k", σ "f", σ "t"] (.atom "res.no") ∧ True) at premise
  change settled h [σ "k", σ "f", σ "g", σ "t"] (.atom "res.no")
  exact at_larger premise.1 premise.2.1 (by simp [Read.res])

private theorem checkedType (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 2) := by
  intro σ premise
  change (specs h "chk.checkRes" [σ "k", σ "f", σ "Γ", σ "a", σ "b", σ "t"]
    (.app (.atom "res.ok") (.atom "unit.mk")) ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "a", σ "b", σ "t", .app (.atom "ev.check") (σ "f")]
    (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y A hk hg ha hb ht plan eqs rules ops
  simp only [Formed] at plan
  obtain ⟨n, hn⟩ := plan
  rw [Step.Heads.chkCheckRes (S := specs h) (h := h) (F := formers h)] at premise
  have result := Option.some.inj (premise.1 K n Γ x y A hk hn hg ha hb ht)
  apply check_sound rules ops (fuel := n)
  unfold Check.check
  rw [← result]
  rfl

private theorem synthesizedType (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 3) := by
  intro σ premise
  change (settled h [σ "k", σ "f", σ "g",
    .app (.app (.app (.atom "task.synth") (σ "Γ")) (σ "a")) (σ "b")]
    (.app (.atom "res.ok") (σ "t")) ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "a", σ "b", σ "t",
    .app (.app (.atom "ev.synth") (σ "f")) (σ "g")] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y A hk hg ha hb ht plan eqs rules ops
  simp only [Formed] at plan
  obtain ⟨n, m, hn, hm⟩ := plan
  have result := (premise.1 K n m (.synth Γ x y) hk hn hm (by simp [Read.task, hg, ha, hb])).2.2
  have value : Conv.runK K m (.synth Γ x y) = .ok A :=
    Option.some.inj (result.symm.trans (by simp [Read.res, ht]))
  exact run_sound rules ops m (.synth Γ x y) A value

private theorem checkedStep (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 4) := by
  intro σ premise
  change (specs h "chk.stepJ" [σ "k", σ "f", σ "Γ", σ "d", σ "n", σ "a"]
    (.app (.atom "res.ok") (.app (.app (.atom "pr.mk") (σ "b")) (σ "t"))) ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "a", σ "b", σ "t",
    .app (.app (.app (.atom "ev.step") (σ "f")) (σ "d")) (σ "n")] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y A hk hg ha hb ht plan eqs rules ops
  simp only [Formed] at plan
  obtain ⟨n, δ, ν, hn, hd, hu⟩ := plan
  rw [Step.Heads.chkStepJ (S := specs h) (h := h) (F := formers h)] at premise
  have result := premise.1 K n Γ δ ν x hk hn hg hd hu ha
  exact stepJ_sound (run_sound rules ops n) rules ops
    (Option.some.inj (result.symm.trans (by simp [Read.res, Read.pair, hb, ht])))

private theorem symmetry (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 5) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "b", σ "a", σ "t", σ "p"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "a", σ "b", σ "t", .app (.atom "ev.symm") (σ "p")]
    (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y A hk hg ha hb ht plan eqs rules ops
  simp only [Formed] at plan
  exact .symm (premise.1.2 K Γ y x A hk hg hb ha ht plan eqs rules ops)

private theorem transitivity (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 6) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "a", σ "m", σ "t", σ "p"] (.atom "yes") ∧
    comparison h [σ "k", σ "Γ", σ "m", σ "b", σ "t", σ "q"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "a", σ "b", σ "t",
    .app (.app (.app (.atom "ev.trans") (σ "m")) (σ "p")) (σ "q")] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y A hk hg ha hb ht plan eqs rules ops
  simp only [Formed] at plan
  obtain ⟨m, hm, p, q⟩ := plan
  exact .trans (premise.1.2 K Γ x m A hk hg ha hm ht p eqs rules ops)
    (premise.2.1.2 K Γ m y A hk hg hm hb ht q eqs rules ops)

private theorem conversion (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 7) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "a", σ "b", spine "e.sort" [σ "u"], σ "p"] (.atom "yes") ∧
    comparison h [σ "k", σ "Γ", σ "x", σ "y", σ "a", σ "q"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", σ "x", σ "y", σ "b",
    spine "ev.cast" [σ "a", σ "u", σ "p", σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ x y B hk hg hx hy hb plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed] at plan
  obtain ⟨A, u, ha, hu, p, q⟩ := plan
  exact .defeqDF
    (premise.1.2 K Γ A B (.sort u) hk hg ha hb (by simp [spine, Read.expr, hu]) p eqs rules ops)
    (premise.2.1.2 K Γ x y A hk hg hx hy ha q eqs rules ops)

private theorem application (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 8) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "f", σ "g", spine "e.pi" [σ "a", σ "b"], σ "p"] (.atom "yes") ∧
    comparison h [σ "k", σ "Γ", σ "x", σ "y", σ "a", σ "q"] (.atom "yes") ∧
    specs h "e.inst" [σ "b", σ "x", .atom "nat.z"] (σ "t") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", spine "e.app" [σ "f", σ "x"], spine "e.app" [σ "g", σ "y"],
    σ "t", spine "ev.app" [σ "a", σ "b", σ "p", σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ ax by' T hk hg hax hby ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hax hby
  obtain ⟨A, B, ha, hb, p, q⟩ := plan
  obtain ⟨f, hf, x, hx, rfl⟩ := hax
  obtain ⟨g, hg', y, hy, rfl⟩ := hby
  rw [Term.Heads.eInst (S := specs h) (h := h)] at premise
  have inst := Option.some.inj (ht.symm.trans (premise.2.2.1 B x 0 hb hx rfl))
  subst T
  exact .appDF
    (premise.1.2 K Γ f g (.forallE A B) hk hg hf hg' (by simp [spine, Read.expr, ha, hb]) p eqs rules ops)
    (premise.2.1.2 K Γ x y A hk hg hx hy ha q eqs rules ops)

private theorem extend_context {h : Host} {a g : KVal} {A Γ}
    (ha : Read.expr h a = some A) (hg : Read.ctx h g = some Γ) :
    Read.ctx h (spine "lds.cons" [spine "ld.c" [a], g]) = some (.cdecl A :: Γ) := by
  unfold Read.ctx at *
  simp [spine, Read.list, Read.ld, ha, hg]

private theorem abstraction (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 9) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "a", σ "b", spine "e.sort" [σ "u"], σ "p"] (.atom "yes") ∧
    comparison h [σ "k", spine "lds.cons" [spine "ld.c" [σ "a"], σ "Γ"],
      σ "x", σ "y", σ "t", σ "q"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", spine "e.lam" [σ "a", σ "x"], spine "e.lam" [σ "b", σ "y"],
    spine "e.pi" [σ "a", σ "t"], spine "ev.lam" [σ "u", σ "p", σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ ax by' Ty hk hg hax hby ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hax hby ht
  obtain ⟨u, hu, p, q⟩ := plan
  obtain ⟨A, ha, x, hx, rfl⟩ := hax
  obtain ⟨B, hb, y, hy, rfl⟩ := hby
  obtain ⟨A', ha', T, hT, rfl⟩ := ht
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact .lamDF
    (premise.1.2 K Γ A B (.sort u) hk hg ha hb (by simp [spine, Read.expr, hu]) p eqs rules ops)
    (premise.2.1.2 K _ x y T hk (extend_context ha hg) hx hy hT q eqs rules ops)

private theorem product (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 10) := by
  intro σ premise
  change (comparison h [σ "k", σ "Γ", σ "a", σ "b", spine "e.sort" [σ "u"], σ "p"] (.atom "yes") ∧
    comparison h [σ "k", spine "lds.cons" [spine "ld.c" [σ "a"], σ "Γ"],
      σ "x", σ "y", spine "e.sort" [σ "v"], σ "q"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k", σ "Γ", spine "e.pi" [σ "a", σ "x"], spine "e.pi" [σ "b", σ "y"],
    spine "e.sort" [spine "lv.imax" [σ "u", σ "v"]],
    spine "ev.pi" [σ "u", σ "v", σ "p", σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ ax by' Ty hk hg hax hby ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hax hby
  obtain ⟨u, v, hu, hv, p, q⟩ := plan
  obtain ⟨A, ha, x, hx, rfl⟩ := hax
  obtain ⟨B, hb, y, hy, rfl⟩ := hby
  simp [spine, Read.expr, Read.level, hu, hv] at ht
  subst Ty
  exact .forallEDF
    (premise.1.2 K Γ A B (.sort u) hk hg ha hb (by simp [spine, Read.expr, hu]) p eqs rules ops)
    (premise.2.1.2 K _ x y (.sort v) hk (extend_context ha hg) hx hy
      (by simp [spine, Read.expr, hv]) q eqs rules ops)

private def encodedSetting (σ : String → KVal) : KVal :=
  spine "kx" [σ "ext", σ "pg", σ "e", σ "eqs", σ "ops", σ "u", .atom "safety.safe"]

private def conditions (h : Host) (σ : String → KVal) (l : KVal) : Prop :=
  specs h "decl.fresh" [σ "e", σ "n"] (.atom "bool.t") ∧
  specs h "name.quot" [σ "n"] (.atom "bool.f") ∧
  specs h "e.levelWF" [σ "u", σ "t"] (.atom "bool.t") ∧
  specs h "e.levelWF" [σ "u", σ "v"] (.atom "bool.t") ∧
  comparison h [encodedSetting σ, .atom "lds.nil", σ "t", σ "t", spine "e.sort" [l], σ "p"] (.atom "yes") ∧
  comparison h [encodedSetting σ, .atom "lds.nil", σ "v", σ "v", σ "t", σ "q"] (.atom "yes") ∧ True

private theorem conditions_sound {h : Host} {σ : String → KVal} {l : KVal}
    {x g E old ar u n U t v} {eqs : Equation → Prop}
    (req : conditions h σ l)
    (hx : Read.bool (σ "ext") = some x) (hg : Read.pg (σ "pg") = some g)
    (he : Read.env h (σ "e") = some E) (hd : Read.eqns h (σ "eqs") = some old)
    (ha : Read.ops (σ "ops") = some ar) (hl : Read.level l = some u)
    (p : Formed h (σ "p")) (q : Formed h (σ "q"))
    (hn : Read.name h (σ "n") = some n) (hu : Read.nat (σ "u") = some U)
    (ht : Read.expr h (σ "t") = some t) (hv : Read.expr h (σ "v") = some v)
    (rules : ∀ df ∈ old, eqs df) (ops : ∀ op ∈ ar, op.Family x g E eqs U .safe) :
    E.lookup n = none ∧ isQuotFamily n = false ∧ t.LevelWF U ∧ v.LevelWF U ∧
      TypedHasType x g E eqs U .safe [] t (.sort u) ∧ TypedHasType x g E eqs U .safe [] v t := by
  obtain ⟨fresh, reserved, wfT, wfV, type, value, _⟩ := req
  rw [Consts.Heads.declFresh (S := specs h) (h := h)] at fresh
  rw [Consts.Heads.nameQuot (S := specs h) (h := h)] at reserved
  rw [Term.Heads.eLevelWF (S := specs h) (h := h)] at wfT wfV
  let k : Setting := ⟨x, g, E, old, ar, U, .safe⟩
  have setting : Read.kx h (encodedSetting σ) = some k := by
    simp [encodedSetting, spine, Read.kx, hx, hg, he, hd, ha, hu, Read.safety, k]
  have empty : Read.ctx h (.atom "lds.nil") = some [] := rfl
  refine ⟨Option.isNone_iff_eq_none.mp (Option.some.inj (fresh E n he hn).symm), ?_,
    of_decide_eq_true (Option.some.inj (wfT U t hu ht).symm),
    of_decide_eq_true (Option.some.inj (wfV U v hu hv).symm),
    type.2 k [] t t (.sort u) setting empty ht ht (by simp [spine, Read.expr, hl]) p eqs rules ops,
    value.2 k [] v v t setting empty hv hv ht q eqs rules ops⟩
  rw [isQuotFamily_eq]
  exact Option.some.inj (reserved n hn).symm

private theorem theoremRule (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 11) := by
  intro σ premise
  change conditions h σ (.atom "lv.zero") at premise
  change admission h [σ "ext", σ "pg", σ "e", σ "eqs", σ "ops", .atom "lv.zero", σ "p",
    σ "q", spine "d.thm" [σ "n", σ "u", σ "t", σ "v"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro x g E old ar l d hx hg he hd ha hl p q read eqs policy rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.decl, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at read
  obtain ⟨n, hn, U, hu, t, ht, v, hv, rfl⟩ := read
  obtain ⟨fresh, quot, scopeT, scopeV, type, value⟩ :=
    conditions_sound premise hx hg he hd ha hl p q hn hu ht hv rules (ops U .safe)
  simp only [Read.level, Option.some.injEq] at hl
  subst l
  exact TypedDeclStep.addThm n U t v .zero fresh quot scopeT scopeV type (by decide) value

private theorem definitionRule (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 12) := by
  intro σ premise
  change conditions h σ (σ "l") at premise
  change admission h [σ "ext", σ "pg", σ "e", σ "eqs", σ "ops", σ "l", σ "p",
    σ "q", spine "d.defn" [σ "n", σ "u", σ "t", σ "v", .atom "safety.safe"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro x g E old ar l d hx hg he hd ha hl p q read eqs policy rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.decl, Read.safety, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at read
  obtain ⟨n, hn, U, hu, t, ht, v, hv, _, rfl, rfl⟩ := read
  obtain ⟨fresh, quot, scopeT, scopeV, type, value⟩ :=
    conditions_sound premise hx hg he hd ha hl p q hn hu ht hv rules (ops U .safe)
  exact TypedDeclStep.addDef n U t v .safe l fresh quot (by decide) (by nofun) scopeT scopeV type value

/-- Checking the body in the extended context and the argument in the
original context justifies beta at the instantiated result type. Both
substitutions are calls to the imported operation. -/
theorem betaRule (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 13) := by
  intro σ premise
  change (comparison h [σ "k", spine "lds.cons" [spine "ld.c" [σ "a"], σ "Γ"],
      σ "b", σ "b", σ "t", σ "p"] (.atom "yes") ∧
    comparison h [σ "k", σ "Γ", σ "x", σ "x", σ "a", σ "q"] (.atom "yes") ∧
    specs h "e.inst" [σ "b", σ "x", .atom "nat.z"] (σ "y") ∧
    specs h "e.inst" [σ "t", σ "x", .atom "nat.z"] (σ "u") ∧ True) at premise
  change comparison h [σ "k", σ "Γ",
    spine "e.app" [spine "e.lam" [σ "a", σ "b"], σ "x"], σ "y", σ "u",
    spine "ev.beta" [σ "t", σ "p", σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ src y U hk hg hsrc hy hu plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hsrc
  obtain ⟨T, ht, p, q⟩ := plan
  obtain ⟨_, ⟨A, ha, b, hb, rfl⟩, x, hx, rfl⟩ := hsrc
  rw [Term.Heads.eInst (S := specs h) (h := h)] at premise
  obtain rfl := Option.some.inj ((premise.2.2.1 b x 0 hb hx rfl).symm.trans hy)
  obtain rfl := Option.some.inj ((premise.2.2.2.1 T x 0 ht hx rfl).symm.trans hu)
  exact .beta (premise.1.2 K _ b b T hk (extend_context ha hg) hb hb ht p eqs rules ops)
    (premise.2.1.2 K Γ x x A hk hg hx hx ha q eqs rules ops)

/-- Equation lookup records the position even when two entries have equal
endpoints. A query may select only a declaration in that list. -/
private theorem lawHead (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 14) := by
  intro σ _
  change selected h [spine "eqns.cons" [σ "d", σ "ds"], .atom "nat.z"] (σ "d")
  intro ds i HD HI
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.eqns, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at HD
  obtain ⟨d,hd,_,_,rfl⟩ := HD
  have he : 0 = i := Option.some.inj HI
  exact ⟨d,by rw [← he]; rfl,hd⟩

private theorem lawTail (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 15) := by
  intro σ premise
  change (selected h [σ "ds", σ "i"] (σ "df") ∧ True) at premise
  change selected h [spine "eqns.cons" [σ "d", σ "ds"], spine "nat.s" [σ "i"]] (σ "df")
  intro ds i HD HI
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.eqns, Read.nat, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at HD HI
  obtain ⟨_,_,es,hds,rfl⟩ := HD
  obtain ⟨n,hn,rfl⟩ := HI
  exact premise.1 es n hds hn

/-- An installed equation at a level substitution supplies a typed
comparison. Both sides and the type receive the same substitution. -/
theorem lawInstance (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 16) := by
  intro σ premise
  change (HostRel.eqnsFor h [σ "c", σ "ds"] ∧
    selected h [σ "ds", σ "i"] (spine "eqn.mk" [σ "u",σ "x",σ "y",σ "t",σ "b"]) ∧
    specs h "eqn.allowed" [σ "sf",σ "b"] (.atom "bool.t") ∧
    specs h "e.levelWF" [σ "u",σ "x"] (.atom "bool.t") ∧
    specs h "e.levelWF" [σ "u",σ "y"] (.atom "bool.t") ∧
    specs h "e.levelWF" [σ "u",σ "t"] (.atom "bool.t") ∧
    specs h "lvs.wf" [σ "U",σ "ls"] (.atom "bool.t") ∧
    specs h "lvs.len" [σ "ls"] (σ "u") ∧
    specs h "e.instL" [σ "ls",σ "x"] (σ "a") ∧
    specs h "e.instL" [σ "ls",σ "y"] (σ "z") ∧
    specs h "e.instL" [σ "ls",σ "t"] (σ "T") ∧ True) at premise
  change comparison h [spine "kx" [σ "ext",σ "pg",σ "e",.atom "eqns.host",σ "ops",σ "U",σ "sf"],
    σ "Γ",σ "a",σ "z",σ "T",spine "ev.eqn" [σ "c",σ "ls",σ "i"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ a z T hk _ ha hz hT plan eqs rules _
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.kx, Read.eqns, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hk plan
  obtain ⟨c,ls,i,hc,hls,hi⟩ := plan
  obtain ⟨ext,_,pg,_,E,_,_,rfl,ops,_,U,hU,sf,hs,rfl⟩ := hk
  obtain ⟨available,here,allowed,wx,wy,wt,wls,len,ix,iy,it,_⟩ := premise
  obtain ⟨df,atIndex,hd⟩ := here _ i (available c hc) hi
  have mem := (List.mem_filter.mp (List.mem_of_getElem? atIndex)).1
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.eqn, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hd
  obtain ⟨u,hu,x,hx,y,hy,t,ht,b,hb,rfl⟩ := hd
  rw [Eqn.Heads.eqnAllowed (S := specs h) (h := h)] at allowed
  rw [Term.Heads.eInstL (S := specs h) (h := h)] at ix iy it
  rw [Term.Heads.eLevelWF (S := specs h) (h := h)] at wx wy wt
  rw [Level.Heads.lvsWf (S := specs h)] at wls
  rw [Level.Heads.lvsLen (S := specs h)] at len
  obtain rfl := Option.some.inj (ha.symm.trans (ix ls x hls hx))
  obtain rfl := Option.some.inj (hz.symm.trans (iy ls y hls hy))
  obtain rfl := Option.some.inj (hT.symm.trans (it ls t hls ht))
  exact .extra (rules _ mem)
    (of_decide_eq_true (Option.some.inj (allowed sf b hs hb)).symm)
    (of_decide_eq_true (Option.some.inj (wx u x hu hx)).symm)
    (of_decide_eq_true (Option.some.inj (wy u y hu hy)).symm)
    (of_decide_eq_true (Option.some.inj (wt u t hu ht)).symm)
    (of_decide_eq_true (Option.some.inj (wls U ls hU hls)).symm)
    (Option.some.inj ((len ls hls).symm.trans hu))

/-- The proposition and both inhabitants are checked in the same context. -/
theorem proofIrrelevance (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 17) := by
  intro σ premise
  change (comparison h [σ "k",σ "Γ",σ "t",σ "t",spine "e.sort" [.atom "lv.zero"],σ "p"] (.atom "yes") ∧
    comparison h [σ "k",σ "Γ",σ "h",σ "h",σ "t",σ "q"] (.atom "yes") ∧
    comparison h [σ "k",σ "Γ",σ "g",σ "g",σ "t",σ "r"] (.atom "yes") ∧ True) at premise
  change comparison h [σ "k",σ "Γ",σ "h",σ "g",σ "t",
    spine "ev.irrel" [σ "p",σ "q",σ "r"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ a b t hk hg ha hb ht plan eqs rules ops
  simp only [spine,List.foldl_cons,List.foldl_nil,Formed] at plan
  exact .proofIrrel (premise.1.2 K Γ t t (.sort .zero) hk hg ht ht rfl plan.1 eqs rules ops)
    (premise.2.1.2 K Γ a a t hk hg ha ha ht plan.2.1 eqs rules ops)
    (premise.2.2.1.2 K Γ b b t hk hg hb hb ht plan.2.2 eqs rules ops)

/-- The scrutinee can come from an earlier comparison. The field type and
dependency guard are still checked by the declared projection operation. -/
theorem projection (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 18) := by
  intro σ premise
  change (comparison h [σ "k",σ "Γ",σ "x",σ "y",σ "a",σ "p"] (.atom "yes") ∧
    specs h "chk.projAt" [σ "k",σ "f",σ "Γ",σ "n",σ "i",σ "x",σ "a"]
      (.app (.atom "res.ok") (σ "t")) ∧ True) at premise
  change comparison h [σ "k",σ "Γ",spine "e.proj" [σ "n",σ "i",σ "x"],
    spine "e.proj" [σ "n",σ "i",σ "y"],σ "t",spine "ev.proj" [σ "a",σ "f",σ "p"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ src dst T hk hg hs hd ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hs hd
  obtain ⟨A,f,ha,hf,p⟩ := plan
  obtain ⟨n,hn,i,hi,x,hx,rfl⟩ := hs
  obtain ⟨_,hn',_,hi',y,hy,rfl⟩ := hd
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  obtain rfl := Option.some.inj (hi.symm.trans hi')
  rw [Proj.Heads.chkProjAt (S := specs h) (h := h) (F := formers h)] at premise
  have checked := premise.2.1 K f Γ n i x A hk hf hg hn hi hx ha
  exact projAt_sound (run_sound rules ops f)
    (premise.1.2 K Γ x y A hk hg hx hy ha p eqs rules ops)
    (Option.some.inj (checked.symm.trans (by simp [Read.res, ht])))

/-- A constructor field is selected past the parameters. The projection
and the selected value must both inhabit the claimed type. Each argument
also checks against its domain in the instantiated constructor telescope. -/
theorem projectionBeta (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 19) := by
  intro σ premise
  let k := spine "kx" [.atom "bool.t",σ "pg",σ "e",σ "ds",σ "ops",σ "U",σ "sf"]
  let pr := spine "e.proj" [σ "n",σ "i",σ "x"]
  change (specs h "chk.structRec" [σ "e",σ "n"] (spine "opt.some"
      [spine "sr.mk" [σ "u",σ "a",σ "b",σ "r",σ "c",σ "v",σ "f",
        σ "ts",σ "l",σ "doms",σ "body"]]) ∧
    specs h "e.spine" [σ "x",.atom "es.nil"]
      (spine "pr.mk" [spine "e.const" [σ "c",σ "ls"],σ "args"]) ∧
    specs h "nat.lt" [σ "i",σ "f"] (.atom "bool.t") ∧
    specs h "nat.add" [σ "a",σ "f"] (σ "m") ∧ specs h "es.len" [σ "args"] (σ "m") ∧
    specs h "nat.add" [σ "a",σ "i"] (σ "j") ∧
    specs h "es.get" [σ "args",σ "j"] (spine "opt.some" [σ "y"]) ∧
    specs h "lvs.len" [σ "ls"] (σ "v") ∧
    specs h "e.forallTel" [σ "doms",σ "body"] (σ "ty") ∧
    specs h "e.instL" [σ "ls",σ "ty"] (σ "tyL") ∧
    specs h "chk.walk" [k,σ "fuel",σ "Γ",.atom "gd.arg",.atom "nat.z",σ "tyL",σ "args"]
      (spine "res.ok" [σ "rest"]) ∧
    comparison h [k,σ "Γ",pr,pr,σ "t",σ "p"] (.atom "yes") ∧
    comparison h [k,σ "Γ",σ "y",σ "y",σ "t",σ "q"] (.atom "yes") ∧ True) at premise
  change comparison h [k,σ "Γ",pr,σ "y",σ "t",spine "ev.field" [σ "fuel",σ "p",σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ src y T hk hg hs hy ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed] at plan
  obtain ⟨fuel,hfuel,lplan,rplan⟩ := plan
  obtain ⟨sr,sp,lt,plus,len,index,atIndex,ul,tel,inst,checked,lhs,rhs,_⟩ := premise
  rw [Conv.Heads.chkWalk (S := specs h) (h := h) (F := formers h)] at checked
  have checkArgs := fun T xs => checked K fuel Γ none 0 T xs hk hfuel hg rfl rfl
  have sound : ResSound K.ext K.pg K.E eqs K.U K.safety (Conv.runK K fuel) :=
    run_sound rules ops fuel
  have hp := lhs.2 K Γ src src T hk hg hs hs ht lplan eqs rules ops
  have hq := rhs.2 K Γ y y T hk hg hy hy ht rplan eqs rules ops
  simp only [k, pr, spine, List.foldl_cons, List.foldl_nil, Read.kx, Read.expr,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hk hs
  obtain ⟨ext,he,pg,_,E,hE,ds,_,ar,_,U,_,sf,_,rfl⟩ := hk
  obtain ⟨n,hn,i,hi,x,hx,rfl⟩ := hs
  rw [Proj.Heads.chkStructRec (S := specs h) (h := h) (F := formers h)] at sr
  rw [Term.Heads.eSpine (S := specs h) (h := h)] at sp
  rw [Term.Heads.esLen (S := specs h) (h := h)] at len
  rw [Term.Heads.esGet (S := specs h) (h := h)] at atIndex
  rw [Data.Heads.natLt (S := specs h)] at lt
  rw [Prim.Heads.natAdd (S := specs h)] at plus index
  rw [Level.Heads.lvsLen (S := specs h)] at ul
  rw [Tel.Heads.eForallTel (S := specs h) (h := h)] at tel
  rw [Term.Heads.eInstL (S := specs h) (h := h)] at inst
  have record := sr E n hE hn
  have args := sp x [] hx rfl
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.opt, Read.structRec, Read.pair,
    Read.expr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.some.injEq] at record args
  obtain ⟨_,⟨u,_,a,ha,b,_,r,_,c,hc,v,hv,f,hf,ts,_,l,_,ds',hds,body,hbody,rfl⟩,hr⟩ := record
  obtain ⟨_,⟨_,hc',ls,hls,rfl⟩,xs,hxs,hsp⟩ := args
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨_,_,_,_,_,h1,h2,hts,hds'⟩ := structRec?_sound hr.symm
  have count : ls.length = v := Option.some.inj ((ul ls hls).symm.trans hv)
  have walked := checkArgs _ xs (inst ls _ hls (tel _ _ hds hbody)) hxs
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.res, Option.map_eq_some_iff] at walked
  obtain ⟨_,_,doneWalk⟩ := walked
  obtain ⟨⟨rs,ds,bs⟩, hw, _⟩ := Res.map_eq_ok doneWalk.symm
  obtain ⟨nrs, nds, nbs, h0, hst, hin, hty⟩ :=
    walk_sound (G := fun _ val dom _ => TypedDefEq ext pg E eqs U sf Γ val val dom)
      (fun _ _ _ _ _ h => typedAt_sound sound h) hw
  have hlt : i < f := of_decide_eq_true (Option.some.inj (lt i f hi hf)).symm
  have hlen := Option.some.inj ((len xs hxs).symm.trans (plus a f ha hf))
  have hval := atIndex xs (a + i) hxs (index a i ha hi)
  have get : xs[a + i]? = some y := Option.some.inj (hval.symm.trans (by simp [spine, Read.opt, hy]))
  have hspine := spine_eq hsp.symm
  subst x
  rw [hlen] at nrs nds nbs
  have hk : ∀ j : Fin (a + f), j.val < xs.length := fun j => by rw [hlen]; exact j.isLt
  exact .projBeta (Option.some.inj he).symm h1 h2 hts hds' count hlt hlen get nrs nds nbs h0
    (fun j => hst j.val (hk j)) (fun j => hin j.val (hk j)) (fun j => hty j.val (hk j)) hp hq

private theorem prefixNil (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 20) := by
  intro σ _
  exact ⟨rfl, .nil (σ "Γ")⟩

private theorem prefixCons (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 21) := by
  intro σ premises
  change initialContext [σ "s", σ "Γ"] (.atom "yes") ∧ True at premises
  exact ⟨rfl, .cons (σ "d") premises.1.2⟩

/-- The subproof and its context are separate premises. Matching both
identifies the exact telescope retained in the larger judgment. -/
theorem outerContext (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 22) := by
  intro σ premises
  change initialContext [σ "s", σ "Γ"] (.atom "yes") ∧
    comparison h [σ "k", σ "s", σ "x", σ "y", σ "t", σ "p"] (.atom "yes") ∧ True at premises
  change comparison h [σ "k", σ "Γ", σ "x", σ "y", σ "t",
    spine "ev.outer" [σ "s", σ "p"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Δ x y A setting target left right type plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed] at plan
  obtain ⟨Γ, source, earlier⟩ := plan
  exact ContextPrefix.transport premises.1.2 source target
    (premises.2.1.2 K Γ x y A setting source left right type earlier eqs rules ops)

private theorem definition_context {h : Host} {a x g : KVal} {A v Γ}
    (ha : Read.expr h a = some A) (hx : Read.expr h x = some v) (hg : Read.ctx h g = some Γ) :
    Read.ctx h (spine "lds.cons" [spine "ld.l" [a,x],g]) = some (.ldecl A v :: Γ) := by
  unfold Read.ctx at *
  simp [spine, Read.list, Read.ld, ha, hx, hg]

private theorem extensions_enabled {h : Host} {pg e ds ops U sf : KVal} {K : Setting}
    (hk : Read.kx h (spine "kx" [.atom "bool.t",pg,e,ds,ops,U,sf]) = some K) :
    K.ext = true := by
  simp only [spine, List.foldl_cons, List.foldl_nil, Read.kx, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hk
  obtain ⟨_, he, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hk
  exact (Option.some.inj he).symm

/-- Compare both declarations and then the bodies under the left local
definition. The codomain uses that definition's actual value. -/
theorem letRule (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 23) := by
  intro σ premise
  let k := spine "kx" [.atom "bool.t",σ "pg",σ "e",σ "ds",σ "ops",σ "U",σ "sf"]
  let localCtx := spine "lds.cons" [spine "ld.l" [σ "a",σ "x"],σ "Γ"]
  change (comparison h [k,σ "Γ",σ "a",σ "b",spine "e.sort" [σ "u"],σ "p"] (.atom "yes") ∧
    comparison h [k,σ "Γ",σ "x",σ "y",σ "a",σ "q"] (.atom "yes") ∧
    comparison h [k,localCtx,σ "v",σ "w",σ "t",σ "r"] (.atom "yes") ∧
    specs h "e.inst" [σ "t",σ "x",.atom "nat.z"] (σ "T") ∧ True) at premise
  change comparison h [k,σ "Γ",spine "e.let" [σ "a",σ "x",σ "v"],
    spine "e.let" [σ "b",σ "y",σ "w"],σ "T",
    spine "ev.let" [σ "u",σ "t",σ "p",σ "q",σ "r"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ src dst T hk hg hs hd ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hs hd
  obtain ⟨u, B, hu, hb, p, q, r⟩ := plan
  obtain ⟨A, ha, x, hx, v, hv, rfl⟩ := hs
  obtain ⟨A', ha', y, hy, w, hw, rfl⟩ := hd
  rw [Term.Heads.eInst (S := specs h) (h := h)] at premise
  obtain rfl := Option.some.inj ((premise.2.2.2.1 B x 0 hb hx rfl).symm.trans ht)
  exact .letDF (extensions_enabled hk)
    (premise.1.2 K Γ A A' (.sort u) hk hg ha ha' (by simp [spine, Read.expr, hu]) p eqs rules ops)
    (premise.2.1.2 K Γ x y A hk hg hx hy ha q eqs rules ops)
    (premise.2.2.1.2 K _ v w B hk (definition_context ha hx hg) hv hw hb r eqs rules ops)

/-- Zeta substitutes in both the body and its type. Its body premise
records the same local definition as the source term. -/
theorem zetaRule (h : Host) : ValSoundW (meanings h) (hostRelations h) (site 24) := by
  intro σ premise
  let k := spine "kx" [.atom "bool.t",σ "pg",σ "e",σ "ds",σ "ops",σ "U",σ "sf"]
  let localCtx := spine "lds.cons" [spine "ld.l" [σ "a",σ "x"],σ "Γ"]
  change (comparison h [k,σ "Γ",σ "x",σ "x",σ "a",σ "p"] (.atom "yes") ∧
    comparison h [k,localCtx,σ "b",σ "b",σ "t",σ "q"] (.atom "yes") ∧
    specs h "e.inst" [σ "b",σ "x",.atom "nat.z"] (σ "y") ∧
    specs h "e.inst" [σ "t",σ "x",.atom "nat.z"] (σ "T") ∧ True) at premise
  change comparison h [k,σ "Γ",spine "e.let" [σ "a",σ "x",σ "b"],σ "y",σ "T",
    spine "ev.zeta" [σ "t",σ "p",σ "q"]] (.atom "yes")
  refine ⟨rfl, ?_⟩
  intro K Γ src y T hk hg hs hy ht plan eqs rules ops
  simp only [spine, List.foldl_cons, List.foldl_nil, Formed, Read.expr, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at plan hs
  obtain ⟨B, hb, p, q⟩ := plan
  obtain ⟨A, ha, x, hx, v, hv, rfl⟩ := hs
  rw [Term.Heads.eInst (S := specs h) (h := h)] at premise
  obtain rfl := Option.some.inj ((premise.2.2.1 v x 0 hv hx rfl).symm.trans hy)
  obtain rfl := Option.some.inj ((premise.2.2.2.1 B x 0 hb hx rfl).symm.trans ht)
  exact .zeta (extensions_enabled hk)
    (premise.1.2 K Γ x x A hk hg hx hx ha p eqs rules ops)
    (premise.2.1.2 K _ v v B hk (definition_context ha hx hg) hv hv hb q eqs rules ops)

theorem additional_rules (h : Host) :
    ∀ r ∈ additions, ValSoundW (meanings h) (hostRelations h) r := by
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  have : ∀ j, ValSoundW (meanings h) (hostRelations h) (site j) := by
    intro j
    fin_cases j
    · exact settledValue h
    · exact settledRefusal h
    · exact checkedType h
    · exact synthesizedType h
    · exact checkedStep h
    · exact symmetry h
    · exact transitivity h
    · exact conversion h
    · exact application h
    · exact abstraction h
    · exact product h
    · exact theoremRule h
    · exact definitionRule h
    · exact betaRule h
    · exact lawHead h
    · exact lawTail h
    · exact lawInstance h
    · exact proofIrrelevance h
    · exact projection h
    · exact projectionBeta h
    · exact prefixNil h
    · exact prefixCons h
    · exact outerContext h
    · exact letRule h
    · exact zetaRule h
  simpa only [site, Fin.cast_cast, Fin.cast_refl, id_eq] using this (i.cast length)

private def inherited (c : String) : Bool :=
  c != "eqns.get" && c != "settled" && c != "compare" && c != "judge.safe" && c != "ctx.prefix"

private def oldHead : OSLF.MeTTaIL.Syntax.Pattern → Bool
  | .apply c _ => inherited c
  | _ => false

private def oldPremise : WPremise → Bool
  | .congruence s _ => oldHead s
  | _ => true

private theorem kept (h : Host) (c : String) (old : inherited c = true) :
    meanings h c = specs h c := by
  simp only [inherited, Bool.and_eq_true, bne_iff_ne] at old
  obtain ⟨⟨⟨⟨select, final⟩, compare⟩, judge⟩, initial⟩ := old
  unfold meanings
  split
  · exact False.elim (initial rfl)
  · exact False.elim (select rfl)
  · exact False.elim (final rfl)
  · exact False.elim (compare rfl)
  · exact False.elim (judge rfl)
  · rfl

private theorem uses_original (h : Host) (σ : String → KVal) (ps : List WPremise)
    (old : ps.all oldPremise = true) :
    premsW (meanings h) (hostRelations h) σ ps →
      premsW (specs h) (hostRelations h) σ ps := by
  induction ps with
  | nil => exact id
  | cons p tail ih =>
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp old
    rintro ⟨first, rest⟩
    refine ⟨?_, ih ht rest⟩
    cases p <;> try exact first
    rename_i lhs rhs
    cases lhs <;> try exact first
    rename_i c args
    simp only [premW, kept h c hp] at first
    exact first

def program := rows ++ additions

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem fresh_heads :
    rows.all (fun r => oldHead r.left && r.premises.all oldPremise) = true := by decide +kernel

private theorem validated :
    rowsShapeB program = true ∧ allRangeRestrictedBool program = true :=
  checked_append (fun r => r.premises.all callsAppW) rows additions
    KernelModule.source_shape KernelModule.source_restricted
    (show rowsShapeB additions = true by decide +kernel)
    (show allRangeRestrictedBool additions = true by decide +kernel)

/-- Every imported rule keeps its original meaning when the new heads are present. -/
theorem all_rules (h : Host) : ∀ r ∈ program, ValSoundW (meanings h) (hostRelations h) r := by
  intro r hr
  rcases List.mem_append.mp hr with prior | extra
  · obtain ⟨head, side⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fresh_heads r prior)
    intro σ hp
    have original := covered h r prior σ (uses_original h σ _ side hp)
    cases value : r.left <;> simp only [value, oldHead] at head <;> try contradiction
    rename_i c args
    simp only [value, conclW, kept h c head] at original ⊢
    exact original
  · exact additional_rules h r extra

abbrev SourceFacts := Set (FAtom (Fin program.length))

/-- The proof concerns derivations of the complete list projected from
the selected extension, including any number of nested comparisons. -/
theorem source_sound (h : Host) {facts : SourceFacts}
    (host : HostOK (hostRelations h) facts) {call answer : FTerm (Fin program.length)}
    (derivation : Derives (rowRule program) facts call answer) :
    CallSound kEval (strictHS (meanings h)) call answer :=
  derives_sound_of_rows
    (rowSound_of_written host validated.1 validated.2 (all_rules h)) derivation

/-- A call and answer in the ground value interpretation of the extension. -/
def Observed (facts : SourceFacts) (head : String) (args : List KVal) (result : KVal) : Prop :=
  ∃ ts w, Derives (rowRule program) facts (mkApp head ts) w ∧
    sequenceOption (ts.map (evalTerm kEval)) = some args ∧ evalTerm kEval w = some result

variable {h : Host} {facts : SourceFacts}

theorem Observed.sound {c : String} {xs : List KVal} {w : KVal}
    (host : HostOK (hostRelations h) facts) (accepted : Observed facts c xs w) :
    meanings h c xs w := by
  obtain ⟨ts, v, proof, input, output⟩ := accepted
  have ok := (callSound_mkApp_iff _ _ _ _ _).mp (source_sound h host proof) xs input
  rwa [output, strictHS_some] at ok

theorem settled_answer (host : HostOK (hostRelations h) facts)
    {k f g t w : KVal} {K n m T}
    (answer : Observed facts "settled" [k,f,g,t] w)
    (hk : Read.kx h k = some K) (hn : Read.num f = some n)
    (hm : Read.num g = some m) (ht : Read.task h t = some T) :
    n ≤ m ∧ Conv.runK K n T ≠ .out ∧ Read.res (Read.expr h) w = some (Conv.runK K m T) :=
  answer.sound host K n m T hk hn hm ht

/-- A comparison accepted by the authored rules justifies a typed
equality at the exact decoded setting, context and type. -/
theorem comparison_sound (host : HostOK (hostRelations h) facts)
    {k g a b t p w : KVal} {K Γ x y A}
    (answer : Observed facts "compare" [k,g,a,b,t,p] w)
    (hk : Read.kx h k = some K) (hg : Read.ctx h g = some Γ)
    (ha : Read.expr h a = some x) (hb : Read.expr h b = some y)
    (ht : Read.expr h t = some A) (plan : Formed h p)
    {eqs : Equation → Prop} (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety) :
    w = .atom "yes" ∧ TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A :=
  ⟨(answer.sound host).1, (answer.sound host).2 K Γ x y A hk hg ha hb ht plan eqs rules ops⟩

/-- The state after a typed admission adds precisely the decoded record.
An algorithmic check and a derivation give the same kind of extension. -/
theorem admission_sound (host : HostOK (hostRelations h) facts)
    {ext pg e eqL ops l p q d w : KVal} {x g E old ar u D} {eqs : Equation → Prop}
    (answer : Observed facts "judge.safe" [ext, pg, e, eqL, ops, l, p, q, d] w)
    (hx : Read.bool ext = some x) (hg : Read.pg pg = some g)
    (he : Read.env h e = some E) (hd : Read.eqns h eqL = some old)
    (ha : Read.ops ops = some ar) (hl : Read.level l = some u)
    (left : Formed h p) (right : Formed h q) (decl : Read.decl h d = some D)
    (policy : AxiomPolicy) (rules : ∀ df ∈ old, eqs df)
    (licensed : ∀ U s, ∀ op ∈ ar, op.Family x g E eqs U s) :
    w = .atom "yes" ∧ TypedDeclStep x g policy (E, eqs) (D.env E, D.eqs eqs) :=
  ⟨(answer.sound host).1,
    (answer.sound host).2 x g E old ar u D hx hg he hd ha hl left right decl eqs policy rules licensed⟩

/-- Observable typed information, keeping its source derivation and
the decoding of all operands at one host. -/
def ObservedComparison (facts : SourceFacts) (h : Host) (K : Setting)
    (Γ : List LocalDecl) (x y A : Expr) : Prop :=
  ∃ k g a b t p, Observed facts "compare" [k,g,a,b,t,p] (.atom "yes") ∧
    Read.kx h k = some K ∧ Read.ctx h g = some Γ ∧
    Read.expr h a = some x ∧ Read.expr h b = some y ∧ Read.expr h t = some A ∧ Formed h p

variable {K : Setting} {Γ : List LocalDecl} {x y A : Expr} {eqs : Equation → Prop}

theorem ObservedComparison.sound (host : HostOK (hostRelations h) facts)
    (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (proof : ObservedComparison facts h K Γ x y A) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A := by
  obtain ⟨_, _, _, _, _, _, result, hk, hg, ha, hb, ht, formed⟩ := proof
  exact (comparison_sound host result hk hg ha hb ht formed rules ops).2

/-- Verify the operation's finite defining claims without using arithmetic.
The same declarations and equations then support every literal instance
in every context. -/
theorem literal_family (host : HostOK (hostRelations h) facts)
    (rules : ∀ df ∈ K.eqL, eqs df) (empty : K.arithL = [])
    (enabled : K.ext = true) (nat : K.E.lookup natName = some natInductInfo)
    (closed : EnvClosed K.E eqs) {op : NatOp}
    (claims : ∀ c ∈ op.claims, ObservedComparison facts h K (c.ctx.map .cdecl) c.lhs c.rhs c.ty) :
    op.Family K.ext K.pg K.E eqs K.U K.safety := by
  apply NatOp.family enabled nat closed
  intro c hc
  exact (claims c hc).sound host rules (by simp [empty])

/-- The result of using one such operation, changing only the list of
admitted operations. Both phases refer to the same facts. -/
theorem with_operation (host : HostOK (hostRelations h) facts)
    (rules : ∀ df ∈ K.eqL, eqs df) (empty : K.arithL = [])
    (enabled : K.ext = true) (nat : K.E.lookup natName = some natInductInfo)
    (closed : EnvClosed K.E eqs) {op : NatOp}
    (claims : ∀ c ∈ op.claims, ObservedComparison facts h K (c.ctx.map .cdecl) c.lhs c.rhs c.ty)
    (proof : ObservedComparison facts h {K with arithL := [op]} Γ x y A) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A := by
  refine ObservedComparison.sound (K := {K with arithL := [op]}) host rules ?_ proof
  intro op' mem
  obtain rfl := List.mem_singleton.mp mem
  exact literal_family host rules empty enabled nat closed claims

/-- The literal family is uniform in universe count and declaration safety.
It follows a growing environment if all previous lookups and equations
are preserved. The projection policy is fixed to the one stable under
universe instantiation. -/
theorem carry_family {E E' : Env} {later : Equation → Prop} {op : NatOp}
    (closed : EnvClosed E eqs)
    (initial : op.Family true .strictNeverZero E eqs 0 .safe)
    (preserve : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (grow : ∀ df, eqs df → later df) (U : ℕ) (safety : Lean.DefinitionSafety) :
    op.Family true .strictNeverZero E' later U safety := by
  intro Γ m n
  have atU := (initial [] m n).instL_strict (us := []) (U' := U) (by simp)
  have independent : (op.eval m n).instL [] = op.eval m n := by cases op <;> rfl
  rw [independent] at atU
  exact ((atU.safeMono safety).weak0 closed Γ).envMono preserve grow

/-- Derive the arithmetic premises for any list of operations, for both
forms of admission. Each defining comparison uses the common arithmetic-free
prelude, including those shared by several operations. -/
theorem carried_operations {E E' : Env} {old : List Equation} {actions : List NatOp}
    {later : Equation → Prop}
    (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ old, eqs df)
    (nat : E.lookup natName = some natInductInfo) (closed : EnvClosed E eqs)
    (claims : ∀ op ∈ actions, ∀ c ∈ op.claims, ObservedComparison facts h
      ⟨true, .strictNeverZero, E, old, [], 0, .safe⟩ (c.ctx.map .cdecl) c.lhs c.rhs c.ty)
    (preserve : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (grow : ∀ df, eqs df → later df) :
    ∀ U s, ∀ op ∈ actions, op.Family true .strictNeverZero E' later U s := by
  intro U s op member
  have family := literal_family (K := ⟨true, .strictNeverZero, E, old, [], 0, .safe⟩)
    (op := op) host rules rfl rfl nat closed (claims op member)
  exact carry_family closed family preserve grow U s

/-- A declaration after independently checked operation certificates.
The host and declaration list can change between the two runs. Earlier
constants must keep their original records and earlier equations must
remain valid. -/
theorem admission_with_operations {E E' : Env} {old new : List Equation} {actions : List NatOp}
    {later : Equation → Prop} {h' : Host} {facts' : SourceFacts}
    (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ old, eqs df)
    (nat : E.lookup natName = some natInductInfo) (closed : EnvClosed E eqs)
    (claims : ∀ op ∈ actions, ∀ c ∈ op.claims, ObservedComparison facts h
      ⟨true, .strictNeverZero, E, old, [], 0, .safe⟩ (c.ctx.map .cdecl) c.lhs c.rhs c.ty)
    (next : HostOK (hostRelations h') facts') (equations : ∀ df ∈ new, later df)
    (preserve : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (grow : ∀ df, eqs df → later df)
    {request : Request} {policy : AxiomPolicy} {fuel : ℕ} {d : Decl}
    (rd : Request.Reads h' request true .strictNeverZero policy E' new actions fuel d)
    (accepted : Observed facts' "decl.check" request.inputs (.atom "bool.t")) :
    TypedDeclStep true .strictNeverZero policy (E', later) (d.env E', d.eqs later) := by
  have result := accepted.sound next
  change specs h' "decl.check" request.inputs _ at result
  rw [Declarations.Heads.declCheck (S := specs h') (h := h') (F := formers h')] at result
  have check := result true .strictNeverZero policy E' new actions fuel d rd.extension rd.guardPolicy
    rd.admission rd.environment rd.equations rd.arithmetic rd.budget rd.declaration
  apply final_ok_sound (arithL := actions) equations
  · exact carried_operations host rules nat closed claims preserve grow
  · exact ⟨by nofun, fuel, verdict_ok_iff.mpr (Option.some.inj check).symm⟩

#print axioms projected
#print axioms source_sound
#print axioms settled_answer
#print axioms comparison_sound
#print axioms betaRule
#print axioms lawInstance
#print axioms proofIrrelevance
#print axioms projection
#print axioms projectionBeta
#print axioms outerContext
#print axioms letRule
#print axioms zetaRule
#print axioms admission_sound
#print axioms with_operation
#print axioms carried_operations
#print axioms admission_with_operations

end CheckedCalls

end Mettapedia.Languages.Lean.KernelModule
