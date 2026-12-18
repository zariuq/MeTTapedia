module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Models.ZFSetLocalIdentity
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Models.ZFSetReplayDeclaredJSubstitution
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveBasedIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Models.ZFSetReplayContext
import all Init.Prelude

/-!
# Checked open identity elimination with and without motive expansion

Supply both typing trees, including the two lambda domains, to the
existing replay interpretation. Read the resulting values independently
in the local graph model of the native declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetOpenMotiveReplay

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeIndexedFamilies Intrinsic
open NativeJudgmentReplay
open FormationSensitiveBasedIdentity (basedContext genericTerm motiveBody)

def ctx := basedContext contextAXPD (.var 3) (.var 2)

def source := genericTerm (.var (3 : Fin 4)) (.var 2) (.var 1) (.var 0)
def displayed := motiveBody (.var (1 : Fin 4))

def contextCode : ContextCode 6 :=
  (CertificateProposal.context ctx).get (by decide +kernel)

def sourceTree : Code 6 :=
  ((CertificateProposal.term 64 ctx source).get (by decide +kernel)).2

theorem checked : check ctx source displayed contextCode sourceTree = true := by decide +kernel

def inner : Tower.Tm 7 :=
  .pi (.id (.var 6) (.var 5) (.var 0)) (.head (.sort motiveLevel))

def longMotive : Tower.Tm 6 :=
  .lam (.lam (.app (.app (.var 5) (.var 1)) (.var 0)))

def innerFormation : Code 7 :=
  .piForm (.sort elementLevel) (.sort (.succ motiveLevel))
    (.idForm (.sort elementLevel) .var .var .var) .headType

def motiveTree : Code 6 :=
  .lamIntro (.sort identityMotiveLevel)
    (.piForm (.sort elementLevel) (.sort identityMotiveInnerLevel) .var innerFormation)
    (.lamIntro (.sort identityMotiveInnerLevel) innerFormation
      (.appElim (.id (.var 7) (.var 6) (.var 1)) (.head (.sort motiveLevel))
        (.appElim (.var 7)
          (.pi (.id (.var 8) (.var 7) (.var 0)) (.head (.sort motiveLevel))) .var .var)
        .var))

theorem domains : check ctx longMotive (ctx.lookup 3) contextCode motiveTree = true := by
  decide +kernel

/-- Two reductions in the displayed family, not a function eta rule. -/
def contract (y q : Tower.Tm 6) : NativeRelatorConversionChecking.Code 6 :=
  .trans
    (.single (.congAppFun (.betaPi (.lam (.app (.app (.var 5) (.var 1)) (.var 0))) y) q))
    (.single (.betaPi (.app (.app (.var 4) (rename wk y)) (.var 0)) q))

def images : Sub Tower.Head 6 6 :=
  fun i => if i = 3 then longMotive else .var i

def branchTree : Code 6 :=
  .convert (ctx.lookup 2) (.sort motiveLevel) .var
    (.appElim (.id (.var 5) (.var 4) (.var 4)) (.head (.sort motiveLevel))
      (.appElim (.var 5) inner motiveTree .var) (.reflIntro (.var 5) .var))
    (.symm (contract (.var 4) (.refl (.var 4))))

def imageTrees (k : Fin 6) : Code 6 :=
  if k = 3 then motiveTree else if k = 2 then branchTree else .var

theorem checked_images :
    TelescopeArgumentChecking.checkArguments
      (StructuralTypingReplay.check IntrinsicRelator.rules NativeRelatorConversionChecking.check ctx)
      ctx images imageTrees = true := by decide +kernel

def expanded := subst images source

def expansionTree : Code 6 :=
  .convert (subst images displayed) (.sort motiveLevel)
    (NativeJudgmentReplay.substitute images imageTrees source displayed sourceTree)
    ((CertificateProposal.term 64 ctx displayed).get (by decide +kernel)).2
    (contract (.var 1) (.var 0))

theorem both : check ctx source displayed contextCode sourceTree = true ∧
    check ctx expanded displayed contextCode expansionTree = true :=
  ⟨checked,by decide +kernel⟩

theorem not_interchangeable : check ctx expanded displayed contextCode sourceTree = false ∧
    check ctx source displayed contextCode expansionTree = false := by decide +kernel

theorem tree_needed : ZFSetTypeExpressionInterpretation.supported expanded = false := by
  decide +kernel

open Mettapedia.Logic.HOL.Embedding
open ZFSetTraceProofDecoding (truthCode mem_truthCode)
open ZFSetTypeExpressionInterpretation (Environment extend)
open ZFSetReplayInterpretation (assemble)
open ZFSetLocalIdentity
open Mettapedia.TypeTheory.Models.MaterialPathInduction (fibre)

universe u

variable (heads : Tower.Head → ZFSet.{u}) (constants : DeclName → ZFSet.{u})
    {a x p d y q : ZFSet.{u}}

noncomputable def env (a x p d y q : ZFSet.{u}) : Environment.{u} 6 :=
  extend (extend (extend (extend (extend (extend Fin.elim0 a) x) p) d) y) q

noncomputable def read (t : Tower.Tm 6) (tree : Code 6) (e : Environment.{u} 6) :=
  (assemble heads constants tree t displayed).map fun z => z.value e

theorem read_plain (e : Environment.{u} 6) :
    read heads constants source sourceTree e =
      some (act (constants identityEliminateName) (e 5) (e 4) (e 3) (e 2) (e 1) (e 0)) := by rfl

theorem read_expanded (e : Environment.{u} 6) :
    read heads constants expanded expansionTree e = some (act (constants identityEliminateName)
      (e 5) (e 4) (expand (e 5) (e 4) (e 3)) (e 2) (e 1) (e 0)) := by rfl

abbrev U := heads (.sort elementLevel)
abbrev V := heads (.sort motiveLevel)

/-- Validity is calculated from the checked telescope, not postulated
from the desired behavior of either J replay. -/
noncomputable def valid : Environment.{u} 6 → Prop :=
  (ZFSetReplayInterpretation.assembleContext heads constants contextCode ctx).get (by rfl)

theorem inputs (e : Environment.{u} 6) :
    valid heads constants e ↔
      e 5 ∈ U heads ∧ e 4 ∈ e 5 ∧ e 3 ∈ motives (V heads) (e 5) (e 4) ∧
      e 2 ∈ fibre (e 3) (e 4) ∅ ∧ e 1 ∈ e 5 ∧ e 0 ∈ truthCode (e 4 = e 1) := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨⟨⟨_,ha⟩,hx⟩,hp⟩,hd⟩,hy⟩,hq⟩ := h
    exact ⟨ha,hx,hp,hd,hy,hq⟩
  · rintro ⟨ha,hx,hp,hd,hy,hq⟩
    exact ⟨⟨⟨⟨⟨⟨trivial,ha⟩,hx⟩,hp⟩,hd⟩,hy⟩,hq⟩

noncomputable def atType (e : Environment.{u} 6) :=
  ZFSetTypeExpressionInterpretation.interpret heads constants displayed (by decide)
    e

theorem at_type (e : Environment.{u} 6) :
    atType heads constants e = fibre (e 3) (e 1) (e 0) := by rfl

/-- No inaccessible cardinal is needed to interpret these applications.
The interpretation of the one eliminated declaration must be typed
and compute on the two local sets of codes. -/
theorem interpreted
    (typed : constants identityEliminateName ∈ signature (U heads) (V heads))
    (computes : Computes (U heads) (V heads) (constants identityEliminateName))
    (e : Environment.{u} 6) (ok : valid heads constants e) :
    read heads constants source sourceTree e = some (e 2) ∧
    read heads constants expanded expansionTree e = some (e 2) ∧
    e 2 ∈ atType heads constants e ∧ atType heads constants e ∈ V heads := by
  obtain ⟨ha,hx,hp,hd,hy,hq⟩ := (inputs heads constants e).mp ok
  have E := unique typed computes
  rw [read_plain,read_expanded,E,eta_motive hp,compute ha hx hp hd hy hq,at_type]
  refine ⟨rfl,rfl,?_,fibre_allowed hp hy hq⟩
  obtain ⟨empty,same⟩ := (mem_truthCode ..).mp hq
  rwa [empty,← same]

theorem values_agree (e : Environment.{u} 6) (ok : valid heads constants e) :
    read heads constants source sourceTree e =
      read heads constants expanded expansionTree e := by
  obtain ⟨_,_,hp,_⟩ := (inputs heads constants e).mp ok
  rw [read_plain,read_expanded,eta_motive hp]

namespace Controls

open ZFSetDependentProducts.Controls
open Mettapedia.TypeTheory.Models.MaterialPathInduction (beta lam)
open Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls (different)

noncomputable def localHeads : Tower.Head → ZFSet.{u}
  | .sort (.param 0) | .sort (.param 1) => {two}
  | _ => ∅

noncomputable def atJ (name : DeclName) : ZFSet.{u} :=
  if name = identityEliminateName then operator {two} {two} else ∅

noncomputable def specimen (d q : ZFSet.{u}) :=
  env two ∅ (constantMotive two ∅ two) d ∅ q

theorem admitted (hd : d ∈ two) :
    valid localHeads constants (specimen d ∅) := by
  rw [inputs]
  refine ⟨ZFSet.mem_singleton.mpr rfl,empty_mem_two,
    constant_mem (ZFSet.mem_singleton.mpr rfl),?_,empty_mem_two,
    (mem_truthCode ..).mpr ⟨rfl,rfl⟩⟩
  change d ∈ fibre (constantMotive two ∅ two) ∅ ∅
  rwa [constant_method empty_mem_two]

theorem returns (hd : d ∈ two) :
    read localHeads atJ source sourceTree (specimen d ∅) = some d ∧
    read localHeads atJ expanded expansionTree (specimen d ∅) = some d := by
  have eq : atJ.{u} identityEliminateName = operator {two} {two} := by simp [atJ]
  have ok := interpreted localHeads atJ (eq.symm ▸ member _ _)
    (eq.symm ▸ operator_computes _ _) _ (admitted atJ hd)
  exact ⟨ok.1,ok.2.1⟩

theorem wrong_path (d : ZFSet.{u}) :
    ¬ valid localHeads atJ (specimen d (ZFSet.powerset ∅)) ∧
    atType localHeads atJ (specimen d (ZFSet.powerset ∅)) = ∅ := by
  have wrong : ZFSet.powerset (∅ : ZFSet.{u}) ∉ truthCode ((∅ : ZFSet.{u}) = ∅) :=
    fun h => different ((mem_truthCode ..).mp h).1.symm
  constructor
  · intro ok
    exact wrong ((inputs ..).mp ok).2.2.2.2.2
  rw [at_type]
  change fibre (constantMotive two ∅ two) ∅ (ZFSet.powerset (∅ : ZFSet.{u})) = ∅
  rw [fibre,constantMotive,beta _ empty_mem_two,lam,ZFSetTraceProducts.traceApp_graph_outside _ wrong]

end Controls

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.ZFSetOpenMotiveReplay
