module

public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public import Mettapedia.Languages.MM0.GSLTCompilation
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion

/-!
# Exchanging two binders

The declared exchange in `PermutingRule.module` transposes the two bound
names around a process. MM0 can express this operation in one application.
The body depends on both names. Keeping it unchanged while exchanging the
abstractions permutes its *indices*. Reading it at unchanged indices would
alter the process.

The comparison below ranges over every two-name output at the affected
scope. It checks which results are possible, including the cases where
a name is repeated or unused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.BindingExchange

open Kernel
open Mettapedia.GSLT.Compilation
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Engine (RelationEnv)
open DeclaredRewriteRuleControls (body)

def source (i j : Fin 2) : Pattern := .apply "Start" [body i j]
def result (i j : Fin 2) : Pattern := .apply "Result" [body i j]
def exchange (i : Fin 2) : Fin 2 := Fin.rev i

abbrev proc : Syntax.TypeExpr := .base "Proc"

def ready : Bool := match ModuleProgram.read [] DeclaredRewriteRuleControls.PermutingRule.module with
  | .error _ => false
  | .ok e =>
    let L := e.language.eraseBinderMetadata
    (Uniform.DeclaredRewriteRules.compileAt? e proc).isSome &&
    decide (∀ i j : Fin 2,
      Mettapedia.GSLT.LanguageDef.WellSorted.checkOpenPatternWellSorted L
        Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.empty [] proc (source i j) = true ∧
      ReferenceStep.enough RelationEnv.empty L 1 (source i j) = true ∧
      (ReferenceStep.stepsAt RelationEnv.empty L 1 (source i j)).map Prod.snd =
        [result (exchange i) (exchange j)])

set_option maxHeartbeats 1500000 in
theorem ready_eq : ready = true := by decide +kernel

/-- The compiler reads the authored module. At its only moving head a
single reference layer suffices to classify every target, independent
of the number of layers explored by the demand evaluator. -/
theorem compiled :
    ∃ (e : ModuleProgram.Entry) (out : ModuleProgram.Output proc),
      ModuleProgram.read [] DeclaredRewriteRuleControls.PermutingRule.module = .ok e ∧
      Uniform.DeclaredRewriteRules.compileAt? e proc = some out ∧
      ∀ (i j : Fin 2) (t : Pattern),
        (∃ budget, out.askMove RelationEnv.empty [] (source i j) t budget = .yes) ↔
          t = result (exchange i) (exchange j) := by
  have h := ready_eq
  unfold ready at h
  cases read : ModuleProgram.read [] DeclaredRewriteRuleControls.PermutingRule.module with
  | error err => rw [read] at h; contradiction
  | ok e =>
    rw [read] at h
    obtain ⟨hit,spec⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨out,emitted⟩ := Option.isSome_iff_exists.mp hit
    refine ⟨e,out,rfl,emitted,?_⟩
    intro i j t
    obtain ⟨typed,enough,answers⟩ := of_decide_eq_true spec i j
    rw [Uniform.DeclaredRewriteRules.eventual_move_iff emitted _ _
      (Mettapedia.GSLT.LanguageDef.WellSorted.checkOpenPatternWellSorted_sound typed),
      ReferenceStep.step_iff_mem_of_enough enough, answers, List.mem_singleton]

def start (p : Preterm) : Preterm := .app (.term 0) p
def finish (p : Preterm) : Preterm := .app (.term 1) p
def nu (x p : Preterm) : Preterm := .app (.app (.term 2) x) p
def send (x y : Preterm) : Preterm := .app (.app (.term 3) x) y
def move (a b : Preterm) : Preterm := .app (.app (.term 4) a) b

def law (x y p : Preterm) :=
  move (start (nu x (nu y p))) (finish (nu y (nu x p)))

def names : Context := [.bound 0,.bound 0]
def exchangeDecl : TheoremDecl :=
  ⟨names ++ [.regular 1 {0,1}],[],law (.var 0) (.var 1) (.var 2)⟩

/-- Each constructor declaration uses the same generation of dependency
positions as arbitrary finite binding signatures. -/
def theory : Theory where
  sorts := [(0,{}),(1,{}),(2,{ provable := true })]
  terms := [(0,GSLTCompilation.constructor id [([],1)] 1),
    (1,GSLTCompilation.constructor id [([],1)] 1),
    (2,GSLTCompilation.constructor id [([0],1)] 1),
    (3,GSLTCompilation.constructor id [([],0),([],0)] 1),
    (4,GSLTCompilation.constructor id [([],1),([],1)] 2)]
  theorems := [(0,exchangeDecl)]

theorem well_formed : GSLTPresentation.tableWF theory = true := by decide +kernel

/-- The slot indicated by the nearest de Bruijn variable changes at the
target, because the two named binders have exchanged places. -/
def claim (i j k l : Fin 2) : Preterm :=
  let p := send (.var (exchange i).val) (.var (exchange j).val)
  let q := send (.var k.val) (.var l.val)
  move (start (nu (.var 0) (nu (.var 1) p))) (finish (nu (.var 1) (nu (.var 0) q)))

def proof (i j : Fin 2) : ProofWitness :=
  .theoremApp 0 [.var 0,.var 1,send (.var (exchange i).val) (.var (exchange j).val)] []

def Checks (ctx : Context) (p : ProofWitness) (e : Preterm) :=
  p.check theory.termSignature theory.definitionSignature theory.theoremSignature ctx [] e

theorem emit_checks : ∀ i j, Checks names (proof i j)
    (claim i j (exchange i) (exchange j)) = true := by decide +kernel

private def ExchangeShape (e : Preterm) := ∃ x y p, e = law x y p

private theorem subst_law {σ : Substitution} {e : Preterm}
    (h : Preterm.Substitutes σ exchangeDecl.conclusion e) : ExchangeShape e := by
  have hit := h.eval
  cases a : σ 0 <;> cases b : σ 1 <;> cases c : σ 2 <;>
    simp [exchangeDecl,law,move,start,finish,nu,Preterm.substitute,a,b,c] at hit
  exact ⟨_,_,_,hit.symm⟩

private theorem origin {ctx : Context} {e : Preterm}
    (d : Derives theory.termSignature theory.definitionSignature theory.theoremSignature ctx [] e) :
    ExchangeShape e := by
  induction d using Derives.rec (motive_2 := fun es _ => ∀ x ∈ es, ExchangeShape x) with
  | hypothesis h => contradiction
  | @theoremApp n decl _ _ found inst _ _ =>
    cases n with
    | zero =>
      have eq : exchangeDecl = decl := Option.some.inj found
      subst decl
      exact subst_law inst.conclusion
    | succ n => contradiction
  | conversion equal _ ih =>
    rw [← equal.eq_of_no_definitions (fun _ => rfl)]
    exact ih
  | nil => contradiction
  | cons _ _ ih tail =>
    rename_i x h
    rcases List.mem_cons.mp h with rfl | mem
    · exact ih
    · exact tail _ mem

/-- Reflection covers arbitrary proof producers and even larger contexts.
It does not rely on testing the intended witness. -/
theorem reflects {i j k l : Fin 2} {ctx : Context} {p : ProofWitness}
    (checked : Checks ctx p (claim i j k l) = true) : k = exchange i ∧ l = exchange j := by
  obtain ⟨x,y,b,shape⟩ := origin ((derives_iff_checked _ _ _ _ _ _).mpr ⟨p,checked⟩)
  simp only [claim,law,move,start,finish,nu,Preterm.app.injEq,true_and] at shape
  obtain ⟨⟨_,_,left⟩,_,_,right⟩ := shape
  simpa [send,Fin.ext_iff] using right.trans left.symm

/-- Endpoints are encoded independently. A public question about the
declared program is true exactly when a proof of its encoding checks. -/
theorem compiled_iff_mm0 :
    ∃ (e : ModuleProgram.Entry) (out : ModuleProgram.Output proc),
      ModuleProgram.read [] DeclaredRewriteRuleControls.PermutingRule.module = .ok e ∧
      Uniform.DeclaredRewriteRules.compileAt? e proc = some out ∧
      ∀ i j k l, (∃ budget, out.askMove RelationEnv.empty [] (source i j) (result k l) budget = .yes) ↔
        ∃ p, Checks names p (claim i j k l) = true := by
  obtain ⟨e,out,read,emitted,correct⟩ := compiled
  refine ⟨e,out,read,emitted,?_⟩
  intro i j k l
  rw [correct]
  constructor
  · intro same
    have ij : k = exchange i ∧ l = exchange j := by
      simpa [result,body,Fin.ext_iff] using same
    rw [ij.1,ij.2]
    exact ⟨_,emit_checks i j⟩
  · rintro ⟨p,ok⟩
    rw [(reflects ok).1,(reflects ok).2]

theorem capture_impossible (ctx : Context) (p : ProofWitness) :
    Checks ctx p (claim 0 1 0 1) ≠ true :=
  fun h => (by decide : (0 : Fin 2) ≠ exchange 0) (reflects h).1

end Mettapedia.Languages.MM0.BindingExchange
