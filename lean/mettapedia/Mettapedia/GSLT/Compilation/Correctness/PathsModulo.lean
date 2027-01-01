module

public import Mettapedia.GSLT.Compilation.Correctness.EquationFirings
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Finite paths of scoped rewrites and equations

A conversion move uses one instance, at a chosen occurrence. The
direction of travel is independent of which matcher found the instance.
A rule application has a completed proof, with its own local tests.

This reading keeps recursive premise boundaries literal. Movement
between representatives before and after a call is explicit. It can
occur even in a path containing no application of a rewrite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PathsModulo

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open ScopedPremiseCorrespondence (answer)
open ScopedPremiseCorrespondence.ToTransform (Image translate)
open EquationFirings (Law declare)
open Relation (ReflTransGen EqvGen)

variable {size : Nat}

/-- Structural equations are the laws of the declared carriers.
Authored instances come from the compiled equation instructions. -/
structure Library (n : Nat) where
  image : Image n
  laws : List Law
  structural : Pattern → Pattern → Prop

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def compile : Library lang.rewrites.length :=
  ⟨translate env lang, lang.equations.map declare, DerivedInstance lang⟩

namespace Library

variable (lib : Library size)

/-- An index into the actual result list. There may be several matches
of one equation at the same local input. -/
structure Selection (law : Law) where
  dir : Orientation
  depth : Nat
  ambient : Nat
  term : Pattern
  choice : Fin (EquationFirings.fire lib.image depth ambient term (law.atSide dir)).length

def result (law : Law) (p : lib.Selection law) : Pattern :=
  (EquationFirings.fire lib.image p.depth p.ambient p.term (law.atSide p.dir)).get p.choice

/-- Each declaration has one site. Structural laws share a separate site. -/
def site : Option (Fin lib.laws.length) → CallFirings.Schema Pattern
  | some i =>
    { Param := OneHoleContext × lib.Selection (lib.laws.get i)
      take := fun (ctx,p) => ctx.fill p.term
      make := fun (ctx,p) => ctx.fill (lib.result (lib.laws.get i) p) }
  | none =>
    { Param := OneHoleContext × {pair : Pattern × Pattern // lib.structural pair.1 pair.2}
      take := fun (ctx,p) => ctx.fill p.val.1
      make := fun (ctx,p) => ctx.fill p.val.2 }

def equation (s t : Pattern) := CallFirings.Move (CallFirings.program lib.site) s t

def rewrite (s t : Pattern) :=
  ∃ w, SyntacticCalls.Returns (SyntacticCalls.program lib.image) (.inl (.step s)) (answer (w,t))

def travel (s t : Pattern) := lib.equation s t ∨ lib.equation t s

def moveWith (root : Pattern → Pattern → Prop) (s t : Pattern) := root s t ∨ lib.travel s t

abbrev move := lib.moveWith lib.rewrite

def converted := ReflTransGen lib.travel

def stepWith (root : Pattern → Pattern → Prop) (s t : Pattern) :=
  ∃ a b, lib.converted s a ∧ root a b ∧ lib.converted b t

abbrev step := lib.stepWith lib.rewrite

theorem contextual (s t : Pattern) :
    lib.equation s t ↔ ∃ ctx : OneHoleContext, ∃ a b, ctx.fill a = s ∧ ctx.fill b = t ∧
      (EquationFirings.Instance lib.image lib.laws a b ∨ lib.structural a b) := by
  constructor
  · rintro ⟨idx, fire⟩
    obtain ⟨p, rfl, rfl⟩ := CallFirings.instance_of_fires (rules := lib.site) fire
    cases idx with
    | none =>
      obtain ⟨ctx, pair⟩ := p
      exact ⟨ctx, pair.val.1, pair.val.2, rfl, rfl, .inr pair.property⟩
    | some i =>
      obtain ⟨ctx, p⟩ := p
      exact ⟨ctx, p.term, lib.result _ p, rfl, rfl, .inl
        ⟨_, List.get_mem lib.laws i, p.dir, p.ambient, p.depth, List.get_mem _ p.choice⟩⟩
  · rintro ⟨ctx, a, b, rfl, rfl, inst | structural⟩
    · obtain ⟨law, inside, dir, ambient, depth, found⟩ := inst
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp inside
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp found
      exact ⟨some i, CallFirings.fires_of_instance (rules := lib.site) (i := some i)
        (ctx, ⟨dir,depth,ambient,a,j⟩) rfl rfl⟩
    · exact ⟨none, CallFirings.fires_of_instance (rules := lib.site) (i := none)
        (ctx, ⟨(a,b),structural⟩) rfl rfl⟩

end Library

theorem rewrite_iff (s t : Pattern) : (compile env lang).rewrite s t ↔ Fixed.Step env lang s t :=
  SyntacticCalls.returns_iff_step env lang s t

theorem equation_iff (s t : Pattern) :
    (compile env lang).equation s t ↔ EquationStep env lang s t := by
  rw [Library.contextual]
  constructor
  · rintro ⟨ctx, a, b, rfl, rfl, inst | structural⟩
    · exact .inContext ctx (.inl ((EquationFirings.instance_iff env lang a b).mp inst))
    · exact .inContext ctx (.inr structural)
  · rintro ⟨ctx, generator⟩
    exact ⟨ctx, _, _, rfl, rfl, Or.imp (EquationFirings.instance_iff env lang _ _).mpr id generator⟩

#print axioms equation_iff

theorem reverse_conversion {lib : Library size} {s t : Pattern}
    (path : lib.converted s t) : lib.converted t s := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact .head (Or.symm edge) ih

theorem conversion_iff (s t : Pattern) :
    (compile env lang).converted s t ↔ OnePass.Equivalent env lang s t := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | tail _ e ih =>
      refine .trans _ _ _ ih ?_
      rcases e with forward | backward
      · exact .rel _ _ ((equation_iff env lang _ _).mp forward)
      · exact .symm _ _ (.rel _ _ ((equation_iff env lang _ _).mp backward))
  · intro same
    induction same with
    | refl => exact .refl
    | rel _ _ e => exact .single (.inl ((equation_iff env lang _ _).mpr e))
    | symm _ _ _ ih => exact reverse_conversion ih
    | trans _ _ _ _ _ first second => exact first.trans second

theorem step_iff (s t : Pattern) :
    (compile env lang).step s t ↔ OnePass.StepModulo env lang s t := by
  simp only [Library.step, Library.stepWith, OnePass.StepModulo, conversion_iff, rewrite_iff]

/-- The GSLT with the specified source equation and root rewrite relations. -/
abbrev sourceWith (policy : InternalBoundaryPolicy) : GSLT where
  Term := Pattern
  equations := OnePass.equivalentSetoid env lang
  rewrites := OnePass.StepModuloWith env lang policy
  rewrites_resp_left := by
    rintro a b t same ⟨redex, target, first, step, last⟩
    exact ⟨t, ⟨redex, target, .trans _ _ _ (.symm _ _ same) first, step, last⟩, .refl _⟩
  rewrites_resp_right := by
    rintro a b c ⟨redex, target, first, step, last⟩ same
    exact ⟨redex, target, first, step, .trans _ _ _ last same⟩

abbrev source := sourceWith env lang .presentation

section Relative

variable {root : Pattern → Pattern → Prop} {policy : InternalBoundaryPolicy}

theorem conversion_run {lib : Library size} {s t : Pattern}
    (converted : lib.converted s t) : ReflTransGen (lib.moveWith root) s t := by
  induction converted with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (.inr e)

theorem step_run {lib : Library size} {s t : Pattern} (step : lib.stepWith root s t) : ReflTransGen (lib.moveWith root) s t := by
  obtain ⟨a,b,first,fire,last⟩ := step
  exact ((conversion_run first).tail (.inl fire)).trans (conversion_run last)

variable (exactRoot : ∀ s t, root s t ↔ Fixed.StepWith policy env lang s t)

include exactRoot in
theorem relative_step (s t : Pattern) :
    (compile env lang).stepWith root s t ↔ OnePass.StepModuloWith env lang policy s t := by
  simp only [Library.stepWith, OnePass.StepModuloWith, conversion_iff, exactRoot]

include exactRoot in
theorem multi_run {s t : (sourceWith env lang policy).Term} (steps : (sourceWith env lang policy).MultiStep s t) :
    ReflTransGen ((compile env lang).moveWith root) s t := by
  induction steps with
  | refl => exact .refl
  | step edge _ ih => exact (step_run ((relative_step env lang exactRoot _ _).mpr edge)).trans ih

theorem snoc {S : GSLT} {a b c : S.Term} (p : S.MultiStep a b) (edge : S.Step b c) :
    S.MultiStep a c := by
  induction p with
  | refl => exact .step edge (.refl _)
  | step first _ ih => exact .step first (ih edge)

include exactRoot in
/-- Paths may end at any representative. In particular a path of pure
equations represents zero rewrites. -/
theorem relative_reachability (s t : Pattern) :
    ReflTransGen ((compile env lang).moveWith root) s t ↔
      ∃ last, (sourceWith env lang policy).MultiStep s last ∧ (sourceWith env lang policy).Equiv last t := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨_, .refl _, EqvGen.refl _⟩
    | tail _ edge ih =>
      obtain ⟨u, steps, same⟩ := ih
      rcases edge with rewrite | travel
      · exact ⟨_, snoc steps ⟨_, _, same, (exactRoot _ _).mp rewrite, .refl _⟩, EqvGen.refl _⟩
      · exact ⟨u, steps, EqvGen.trans _ _ _ same ((conversion_iff env lang _ _).mp (.single travel))⟩
  · rintro ⟨u, steps, same⟩
    exact (multi_run env lang exactRoot steps).trans (conversion_run ((conversion_iff env lang _ _).mpr same))

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

include exactRoot in
/-- Finite reachability agrees on every equation-invariant observation. -/
theorem relative_observe (φ : EquationPredicate (sourceWith env lang policy)) (s : Pattern) :
    (∃ t, ReflTransGen ((compile env lang).moveWith root) s t ∧ φ.val t) ↔
      (semanticReach (sourceWith env lang policy) φ).val s := by
  rw [semanticReach_spec]
  constructor
  · rintro ⟨t, path, seen⟩
    obtain ⟨u, run, same⟩ := (relative_reachability env lang exactRoot s t).mp path
    exact ⟨u, run, (φ.property same).mpr seen⟩
  · rintro ⟨t, run, seen⟩
    exact ⟨t, multi_run env lang exactRoot run, seen⟩

end Relative

theorem reachability (s t : Pattern) :
    ReflTransGen (compile env lang).move s t ↔
      ∃ last, (source env lang).MultiStep s last ∧ (source env lang).Equiv last t :=
  relative_reachability env lang (policy := .presentation) (rewrite_iff env lang) s t

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

theorem observe (φ : EquationPredicate (source env lang)) (s : Pattern) :
    (∃ t, ReflTransGen (compile env lang).move s t ∧ φ.val t) ↔
      (semanticReach (source env lang) φ).val s :=
  relative_observe env lang (policy := .presentation) (rewrite_iff env lang) φ s

#print axioms conversion_iff
#print axioms step_iff
#print axioms reachability
#print axioms observe

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom test)

def law (guard : String) : Equation where
  name := "guarded"
  typeContext := []
  premises := [.congruence (test (atom guard)) (atom "Ok")]
  left := atom "A"
  right := atom "B"

def guardRule : RewriteRule where
  name := "check"
  typeContext := []
  premises := []
  left := test (atom "B")
  right := atom "Ok"

def exampleLang (guard : String) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "conditional" [] [] [law guard] [guardRule]

def probe (guard : String) : List Pattern :=
  EquationFirings.fire (translate Engine.RelationEnv.empty (exampleLang guard))
    1 0 (atom "A") (declare (law guard)).forward

theorem conditional_instance :
    probe "B" = [atom "B"] ∧ probe "C" = [] := by
  decide +kernel

/-- A proof of A = B is usable backwards under a binder. No application
of the language's rewrite rule is required between the representatives. -/
theorem inside_binder :
    let lib := compile Engine.RelationEnv.empty (exampleLang "B")
    lib.converted (.lambda (some "x") (atom "B")) (.lambda (some "x") (atom "A")) := by
  let lib := compile Engine.RelationEnv.empty (exampleLang "B")
  apply reverse_conversion
  refine ReflTransGen.single (.inl ((lib.contextual _ _).mpr ?_))
  refine ⟨.lambda (some "x") .hole, atom "A", atom "B", rfl, rfl,
    .inl ⟨declare (law "B"), List.mem_singleton_self _, .forward, 0, 1, ?_⟩⟩
  change atom "B" ∈ probe "B"
  rw [conditional_instance.1]
  exact List.mem_singleton_self _

end Examples

#print axioms Examples.conditional_instance
#print axioms Examples.inside_binder

end Mettapedia.GSLT.Compilation.Correctness.PathsModulo
