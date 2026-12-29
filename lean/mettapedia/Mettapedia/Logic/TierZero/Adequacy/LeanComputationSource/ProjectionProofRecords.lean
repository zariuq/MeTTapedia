module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofFill
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReferenceConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackContexts

/-!
# Projection inputs for records with proof-valued fields

For projecting and rebuilding the certificate is a public constructor
row. For computation the projection and selected argument are already
typed at the requested type. Tracking the origin of the projection
lets the proof use irrelevance even after a type conversion.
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
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr convert zeroAt)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open LogicRange (Judged)
open DeclarationOrder (Library)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Spelled)
open ContextualAssumptions (letFacts)
open SelectedSpine (TermAt Host)
open _root_.Lean (Name)

namespace ProofFields

noncomputable section

open Revision (Theory)
open ReadbackTerms (Entered)
open ProjectionLibrary (Tested)
open RecordEta (typeOf)
open ConversionLibrary (Entries)

variable {N : Type} {Ω : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {next : Facts Judged (Names N) (expr :: Ω)} {Γ : List LocalDecl}
    {x y z A B C v : Expr} {d : LocalDecl} {u : VLevel}
variable {M : Places N} {U : Nat} {t : Theory} {root : Scope (Names N) (params U)}
    {P : Name → Prop} {owner ctor : Name} {ls : List VLevel}
    {ps is : List Expr} {i : Nat}

structure Records (old : Library N) (t : Theory) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) : Prop where
  row : ∀ ⦃tn iu ty np ni nn all ctor recFlag reflFlag risk cu nf unsafeAt
      ls ps is ΓT ΔC l v BC⦄, t.allow Features.projections tn →
    t.visible.lookup tn = some (.inductInfo tn iu ty np ni nn all [ctor] recFlag reflFlag risk) →
    t.visible.lookup ctor = some (.ctorInfo ctor cu (Expr.forallTel ΔC BC) tn 0 np nf unsafeAt) →
    ty.ArityForm iu (np + ni) ΓT l → ls.length = iu →
    List.length ps = np → List.length is = ni →
    Compared old env hs (typeOf tn ls (ps ++ is)) (typeOf tn ls (ps ++ is)) (.sort (l.inst ls)) →
    t.fieldGuard (l.inst ls) v →
      ProjectionLibrary.Row old env hs tn ctor ls ps is ((Expr.forallTel ΔC BC).instL ls)
        (Tested old env hs t (l.inst ls) v) ∧ v ≈ VLevel.zero
  eta : ∀ ⦃tn iu ty np nn all ctor reflFlag risk cu nf unsafeAt ls ps ΔC BC x⦄,
    t.allow Features.eta tn →
    t.visible.lookup tn = some (.inductInfo tn iu ty np 0 nn all [ctor] false reflFlag risk) →
    t.visible.lookup ctor = some (.ctorInfo ctor cu (Expr.forallTel ΔC BC) tn 0 np nf unsafeAt) →
    ls.length = iu → List.length ps = np → Compared old env hs x x (typeOf tn ls ps) →
      RecordEta.Display old env hs tn ctor ls ps x nf

structure LibraryData (M : Places N) (old : Library N) (t : Theory) (U : Nat)
    (root : Scope (Names N) (params U)) : Prop where
  entries : Entries M old t U .safe root
  closed : EnvClosed t.visible t.equations
  revision : t.revision = .v438
  definitions : ∀ ⦃n ci v⦄ ⦃us : List VLevel⦄, t.visible.lookup n = some ci →
    constAllowed .safe ci → ci.deltaValue? = some v → (∀ l ∈ us, l.WF U) → us.length = ci.uvars →
    Origin old root (context N U) [] (v.instL us) (ci.type.instL us)
  laws : ∀ ⦃df⦄, t.equations df → Other df.lhs ∧ Other df.rhs
  records : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ⦄,
    Extension root env hs Γ → Records old t env hs

/-- A closed declaration can be used beneath any number of extra
binders. The projection case reuses the sort comparison certified
at publication. The cast case preserves the entire path to it. -/
theorem Origin.reuse {before : Library N}
    (seen : Origin before root (context N U) [] x A)
    (keep : before ⊆ old) (path : Extension root env hs Γ) : Origin old env hs Γ x A := by
  induction seen with
  | variableAt slot => cases slot
  | other shape => exact .other shape
  | projection field => exact .projection (ConversionLibrary.reuse path (field.weaken (fun _ m => keep m)))
  | cast _ changed ih => exact .cast ih (ConversionLibrary.reuse path (changed.weaken (fun _ m => keep m)))

structure ComparedAt (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (x y T : Expr) : Prop where
  answer : Compared old env hs x y T
  left : Origin old env hs Γ x T
  right : Origin old env hs Γ y T

theorem ComparedAt.other (proof : Compared old env hs x y A) (first : Other x) (second : Other y) :
    ComparedAt old env hs Γ x y A :=
  ⟨proof,.other first,.other second⟩

theorem Other.levels (shape : Other x) (ls : List VLevel) : Other (x.instL ls) := by
  cases x with
  | bvar => exact (shape.1 _ rfl).elim
  | proj => exact (shape.2 _ _ _ rfl).elim
  | _ => exact ⟨by nofun,by nofun⟩

theorem numeral (n : Nat) : Other (natLitToConstructor n) := by
  cases n <;> exact ⟨by nofun,by nofun⟩

theorem computed (book : LibraryData M old t U root) (path : Extension root env hs Γ)
    (projection : ComparedAt old env hs Γ (.proj owner i x) (.proj owner i x) A)
    (value : ComparedAt old env hs Γ y y A) :
    ComparedAt old env hs Γ (.proj owner i x) y A :=
  ⟨projection.left.irrelevant (ConversionLibrary.zero path book.entries.levels)
    projection.answer value.answer,projection.left,value.right⟩

theorem proposition (book : LibraryData M old t U root) (path : Extension root env hs Γ)
    (ctx : Entered .introduced U P t .safe Γ) (wf : Revision.Derives t U .safe Γ A A (.sort u))
    (field : Compared old env hs A A (.sort u)) (small : u ≈ VLevel.zero) :
    Compared old env hs A A (.sort .zero) := by
  have scope := ReadbackContexts.levels (fun _ => book.closed) ctx
  have level := ((wf.forget (fun _ => book.closed)).levelScope scope).2.2
  exact (ConversionLibrary.sort (v := .zero) book.entries path level trivial small).change field

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
