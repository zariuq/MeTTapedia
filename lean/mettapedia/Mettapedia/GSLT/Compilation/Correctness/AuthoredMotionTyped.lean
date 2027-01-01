module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionExecution
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionJoint
public import Mettapedia.GSLT.Compilation.Correctness.ObjectScopes

/-!
# Actual replies of a typed conditional trace

Keep the physical choices of the table and the typed premise tree fixed.
An executable check can use a finite supply of returned caller proofs.
Conversely the supplied proof at each selected query is a child of the
joint rule. The other children justify the requested conversions, which
can themselves ask for judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open JointDerivation (Goal System)

variable (P : Program)

open JointDerivation (Reply)
open TypedConversion
open ConversionReads (generated Firing)
open ResolvedEquations (Tables)
open ScopedEquationExecution (Orientation)
open DerivedContexts (OneHoleContext)

variable {l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (B : Tables P.notationLanguage R) (env : Engine.RelationEnv)
  (γ : P.Caller) (domain : Objects.Domain) (Γ : List TypeExpr)
  (s t : Pattern)

theorem typed_contraction (a b : TypeExpr) (x : TypedConversion.Tree B.rules.Site) :
    let G := P.joint B.language env
    let judge := Objects.typing P.ordinary.entry γ.context domain l
    (∃ rs : List (Reply G γ),
      Step (source (Reply.batch rs).provider B.rules) .all judge (Reply.batch rs).equalities
        Γ a b s t x) ↔
      let p := x.ports
      let w := Tree.witness (fun i => (B.rules.index i).val) x
      Step (source (provider p) B.rules) .all judge (generated p.equalities) Γ a b s t x ∧
        ∃ (_ : ConversionReads.Root B.language s w t p) (links : G.Links γ p)
          (children : List (JudgmentCalls.Tree G.signature)), links.justified children := by
  let G := P.joint B.language env
  let judge := Objects.typing P.ordinary.entry γ.context domain l
  refine (System.batches (G := G) (γ := γ) (fun b' =>
    Step (source b'.provider B.rules) .all judge b'.equalities Γ a b s t x)).trans ?_
  refine (joint_step_iff G γ .all judge Γ s t B.rules (fun _ => rfl) a b x).trans ?_
  exact and_congr_right fun _ => exists_congr fun root => exists_congr fun links =>
    exists_congr fun cs => System.contraction_replies root links cs

theorem typed_equation (h : Objects.Advice) (i : Fin B.language.equations.length)
    (side : Orientation) (c : OneHoleContext) (d : ResolvedEquations.Use.Receipt)
    (gs : List (TypedConversion.Tree B.rules.Site)) :
    let G := P.joint B.language env
    let v := B.visit i
    let judge := Objects.typing P.ordinary.entry γ.context domain l
    (∃ rs : List (Reply G γ), ∃ n,
      (Law.replay v side .all Γ s t d (Reply.batch rs).provider B.rules gs
        (Objects.inspect P.ordinary.entry γ.context domain l h)
        (conditional (Reply.batch rs).provider B.language [s,t])).run n) ↔
      let p := Tree.obligations gs
      Law.Checked v side .all judge Γ s t d (provider p) B.rules (generated p.equalities) gs ∧
        ∃ (fire : Firing B.language Γ.length s t (v.compiled.atSide side) p)
          (links : G.Links γ p) (children : List (JudgmentCalls.Tree G.signature)),
          let rule := Tables.issue G γ B rfl i side Γ.length c fire links
          ResolvedEquations.Use.receipt fire = d ∧ B.readSite rule.site = some (v.offer,side) ∧
            links.justified children := by
  let G := P.joint B.language env
  let judge := Objects.typing P.ordinary.entry γ.context domain l
  let test := Objects.inspect P.ordinary.entry γ.context domain l h
  refine (System.batches (G := G) (γ := γ) (fun b => ∃ n,
    (Law.replay (B.visit i) side .all Γ s t d b.provider B.rules gs test
      (conditional b.provider B.language [s,t])).run n)).trans ?_
  refine (Law.joint_replay G γ .all judge Γ s t B rfl i side c d gs test).trans ?_
  refine and_congr_right fun _ => exists_congr fun fire => exists_congr fun links =>
    exists_congr fun cs => and_congr_right fun _ => and_congr_right fun _ => ?_
  let rule := Tables.issue G γ B rfl i side Γ.length c fire links
  exact (G.returned_node rule cs).trans (links.justified_iff cs)

#print axioms typed_contraction
#print axioms typed_equation

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program
