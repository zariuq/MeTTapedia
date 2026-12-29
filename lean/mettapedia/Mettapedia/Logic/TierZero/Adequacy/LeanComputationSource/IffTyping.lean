module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeContexts
import all Lean.Level

/-!
# Typing the fields of the equivalence record

The two parameters are propositions because the visible type former
has two domains equal to Prop. The proof uses regularity, the actual
application spine and agreement of the domains along that spine.
It yields the typed fields and the result of the reconstruction
telescope without assuming a projection or an eta judgment.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Lean4Lean (VLevel)
open ConstructorLookup (first)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open Spec.Check (StructRec)
open Spec.Revision (Theory)
open TypedSpine (Spine DeclaredDomains Shared Fields)
open TypedProjection (Row)
open ReadbackTerms (Entered)
open _root_.Lean (DefinitionSafety)

variable {U : Nat} {t : Theory} {L : List LocalDecl} {p q x : Expr} {s : DefinitionSafety}
    {P : Name → Prop}

def descriptor : StructRec where
  indU := 0
  nP := 2
  nI := 0
  isRec := false
  ctorNm := iffIntroName
  ctorU := 0
  nF := 2
  ΓT := [.sort .zero,.sort .zero]
  lT := .zero
  ΔC := [.sort .zero,.sort .zero,.forallE (.bvar 1) (.bvar 1),.forallE (.bvar 1) (.bvar 3)]
  BC := carrier (.bvar 3) (.bvar 2)

theorem constant (installed : IffInstalled t.visible) :
    Revision.Derives t U s L (.const iffName []) (.const iffName []) canonicalIffType :=
  .constDF installed.1 (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
    (by exact ⟨trivial,trivial,trivial⟩) (by simp) (by simp) rfl .nil

theorem proof_result (pg : ProjGuardPolicy) : ¬ projStructNeverProp pg (descriptor.lT.inst []) := by
  cases pg with
  | strictNeverZero => exact fun h => h [] rfl
  | semEqZero => exact fun h => h rfl

theorem shared (installed : IffInstalled t.visible)
    (domains : DeclaredDomains t U s L (.const iffName []) canonicalIffType) :
    Shared t U s L iffName descriptor [] :=
  ⟨_,domains,constant installed,.next .same (.next .same .stop)⟩

theorem propositions (installed : IffInstalled t.visible)
    (closed : EnvClosed t.visible t.equations) (signature : TypedSpine.Signature t s)
    (types : TypeFormation.Signature t s) (issued : Entered .introduced U P t s L)
    (domains : DeclaredDomains t U s L (.const iffName []) canonicalIffType)
    (typed : Revision.Derives t U s L x x (carrier p q)) :
    Revision.Derives t U s L p p (.sort .zero) ∧ Revision.Derives t U s L q q (.sort .zero) := by
  obtain ⟨_,formed⟩ := TypeFormation.regular closed types issued typed
  have seen : Spine t U s L ((Expr.const iffName []).appN [p,q]) :=
    (TypedSpine.recover closed signature issued formed).1
  have first := domains.argument seen (by nofun) (constant installed)
  have last : Spine t U s L (((Expr.const iffName []).app p).appN [q]) := seen
  exact ⟨first,(domains.apply p).argument last (by nofun) (.appDF (constant installed) first)⟩

theorem implication_type (closed : EnvClosed t.visible t.equations)
    (left : Revision.Derives t U s L p p (.sort .zero))
    (right : Revision.Derives t U s L q q (.sort .zero)) :
    Revision.Derives t U s L (implies p q) (implies p q) (.sort .zero) := by
  have lifted : Revision.Derives t U s (.cdecl p :: L) q.lift q.lift (.sort .zero) :=
    right.weak closed _
  have equal : VLevel.imax .zero .zero ≈ .zero := VLevel.equiv_def.mpr (fun _ => rfl)
  exact .defeqDF (.sortDF (by exact ⟨trivial,trivial⟩) trivial equal) (.forallEDF left lifted)

theorem field_types (current : t.revision = .v438) (closed : EnvClosed t.visible t.equations)
    (left : Revision.Derives t U s L p p (.sort .zero))
    (right : Revision.Derives t U s L q q (.sort .zero)) :
    Fields t U s .zero L (fields p q) 2 := by
  have guard : t.fieldGuard .zero .zero := by
    rw [Theory.fieldGuard,current]
    exact fun _ _ => rfl
  have back := (implication_type closed right left).weak closed (.cdecl (implies p q))
  exact .next ⟨.zero,trivial,implication_type closed left right,guard⟩
    (.next ⟨.zero,trivial,back,guard⟩ .stop)

theorem typed (installed : IffInstalled t.visible)
    (left : Revision.Derives t U s L p p (.sort .zero))
    (right : Revision.Derives t U s L q q (.sort .zero)) :
    Row t U s L iffName descriptor [] [p,q] [] := by
  refine ⟨.entries (v := .zero) installed.1 installed.2 ⟨rfl,.inl rfl⟩ ?_ ?_,
    rfl,rfl,rfl,rfl,rfl,by nofun,?_,.appDF (.appDF (constant installed) left) right⟩
  · intro impossible
    cases impossible
  · simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]
  · change canonicalIffIntroType.LevelWF 0
    decide

theorem result (p q : Expr) :
    ∃ ds : List Expr, ds.length = descriptor.nF ∧
      fields p q = Expr.forallTel ds ((carrier p q).liftN ds.length) := by
  refine ⟨[implies p q,(implies q p).lift],rfl,?_⟩
  change Expr.forallE _ (.forallE _ (((carrier p q).liftN 1 0).liftN 1 1)) = _
  rw [Expr.liftN_liftN_merge _ _ _ _ _ (by decide) (by decide)]
  rfl

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
