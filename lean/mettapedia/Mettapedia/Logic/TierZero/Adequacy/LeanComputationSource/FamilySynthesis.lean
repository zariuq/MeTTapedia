module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexBindings
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexArticle
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering every index from the result syntheses of a group

Reading the application spines under the actual binders generates
all the argument checks. Nonrecursive fields add no such check.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace FamilySynthesis

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open ContextualAssumptions (Locals)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl)
open Spec.FamilyAssignment (Source headers)
open Spec.ProductFormation (region)
open HeaderContexts (Supports atTerm)
open ScopedConstructors (Owners liftOwners)
open ConstructorPositions (Layout depth)
open OrdinaryTerms (Bound)
open PublicFormationSource (slots)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {ns : Owners Ω}
    {hs : Facts Judged (Names N) Ω}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {d : InductDecl} {t : Revision.Theory} {Γ before : List Spec.Expr}
    {x A a : Spec.Expr} {xs ts : List Spec.Expr} {k i : Nat}

open IndexBindings (Aligned)
open ScopedConstructors (readFields domain product arguments)
open Determined (Telescope)
open Elimination (inside)
open ApplicationPath (Synthesizes)
open IndexQuestions (ask row underBinders)

variable {j : Nat} {f : Spec.Field} {fs : List Spec.Field}
    {args : List Spec.Expr} {a' : T (Names N) Ω expr}
    {τ : Telescope (Names N) Ω} {cells : ConstructorTelescope.Domains}
    {owner : Var Ω expr}

/-- Synthesis of a constructor result in the scope of all its fields
or of a recursive occurrence in the scope of its function arguments. -/
def Result (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) :
    {Ω : List (Ty H Empty)} → Facts Judged (Names N) Ω → Var Ω expr →
      Telescope (Names N) Ω → Prop
  | _,hs,v,.result us =>
    ∃ out, Synthesizes M F (Issued old) hs (Returned.indices (.var v) us) (LocalSyntax.sort out)
  | _,hs,v,.add a rest => Result M F old (inside hs a) (.succ v) rest

/-- Only fields that actually refer to a family request a synthesis.
The position in the header selects the particular family. -/
def Recursive (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) (scope : Scope (Names N) Ω)
    (ns : Owners Ω) (hs : Facts Judged (Names N) Ω) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => True
  | .recursive xs i is => ∃ v τ, ns[i]? = some v ∧ product is scope xs = some τ ∧
      Result M F old hs v τ

def Fields (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Owners Ω → Facts Judged (Names N) Ω →
      List Spec.Field → Telescope (Names N) Ω → Prop
  | _,_,_,_,[],.result _ => True
  | _,scope,ns,hs,f::fs,.add a rest =>
    Recursive M F old scope ns hs f ∧ Fields M F old scope.push (liftOwners ns) (inside hs a) fs rest
  | _,_,_,_,_,_ => False

def Checked (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) (d : InductDecl) (scope : Scope (Names N) Ω)
    (ns : Owners Ω) (hs : Facts Judged (Names N) Ω) :=
  ∀ c ∈ d.ctors, ∃ v τ, ns[c.1]? = some v ∧ readFields c.2.ret scope ns c.2.fields = some τ ∧
    Result M F old hs v τ ∧ Fields M F old scope ns hs c.2.fields τ

section
variable (ordered : (old.map Prod.fst).Nodup)

include ordered
set_option smartUnfolding true

theorem at_end {us : List (T (Names N) Ω expr)}
    (locals : Locals hs) (align : Aligned scope ns hs d.types k)
    (hit : ns[i]? = some owner) (shown : arguments scope args = some us)
    (answer : Result M F old hs owner (.result us)) :
    IndexQuestions.Answered F old (ask scope hs args (Spec.Expr.liftTel k 0 (d.indicesOf i))) := by
  obtain ⟨_,_,read,binder⟩ := align.signature hit
  obtain ⟨out,synth⟩ := answer
  exact ArgumentExtraction.answered (Files.declaresOnce M ordered) locals binder
    (ScopedConstructors.aligned shown) read synth

theorem recursive (locals : Locals hs) (align : Aligned scope ns hs d.types k)
    (hit : ns[i]? = some owner) (shown : product args scope xs = some τ)
    (answer : Result M F old hs owner τ) :
    IndexQuestions.Answered F old (underBinders d i args scope hs k xs) := by
  induction xs generalizing Ω k with
  | nil =>
    rw [product,Option.map_eq_some_iff] at shown
    obtain ⟨us,visible,rfl⟩ := shown
    exact at_end ordered locals align hit visible answer
  | cons A xs ih =>
    rw [product] at shown
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shown
    obtain ⟨a,dom,next,read,eq⟩ := shown
    cases eq
    rw [underBinders,dom]
    have place : (liftOwners ns)[i]? = some (.succ owner) := by
      rw [liftOwners,List.getElem?_map,hit]; rfl
    exact ih (locals.inside a) (align.add locals a) place read answer

theorem field (locals : Locals hs) (align : Aligned scope ns hs d.types k)
    (answer : Recursive M F old scope ns hs f) :
    IndexQuestions.Answered F old (IndexQuestions.field d scope hs k f) := by
  unfold Recursive at answer
  unfold IndexQuestions.field
  cases shape : f.kind with
  | nonrecursive => exact IndexQuestions.empty
  | recursive xs j is =>
    rw [shape] at answer
    obtain ⟨_,_,hit,shown,proof⟩ := answer
    exact recursive ordered locals align hit shown proof

theorem constructor (locals : Locals hs) (align : Aligned scope ns hs d.types k)
    (hit : ns[i]? = some owner) (shown : readFields args scope ns fs = some τ)
    (answer : Result M F old hs owner τ) (all : Fields M F old scope ns hs fs τ) :
    IndexQuestions.Answered F old (row d i args scope ns hs k fs) := by
  induction fs generalizing Ω k with
  | nil =>
    rw [readFields,Option.map_eq_some_iff] at shown
    obtain ⟨us,visible,rfl⟩ := shown
    exact at_end ordered locals align hit visible answer
  | cons f fs ih =>
    rw [readFields] at shown
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at shown
    obtain ⟨a,dom,next,read,eq⟩ := shown
    cases eq
    obtain ⟨first,tail⟩ := all
    rw [row,dom,Option.bind_eq_bind,Option.bind_some,IndexQuestions.append]
    have place : (liftOwners ns)[i]? = some (.succ owner) := by
      rw [liftOwners,List.getElem?_map,hit]; rfl
    exact ⟨field ordered locals align first,
      ih (locals.inside a) (align.add locals a) place read answer tail⟩

theorem family (locals : Locals hs) (align : Aligned scope ns hs d.types 0)
    (ok : Checked M F old d scope ns hs) :
    IndexQuestions.Answered F old (IndexQuestions.family d scope ns hs) := by
  apply IndexQuestions.each.mpr
  intro c mem
  obtain ⟨v,τ,hit,words,endAt,all⟩ := ok c mem
  exact constructor ordered locals align hit words endAt all


end

section Article
open ArticleEncoding (Vocabulary Faithful)
open ConstructorArticle (Input)
open FormationSpine (Header enter)
open HeaderScope (owners)
open Spec.ConstructorFormation (Pattern)
open OriginalArticle (Steps)
open Articles (Policy)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open Spec (ConstInfo)
open Spec.FieldUniverses (Assignment group annotate)
open Spec.FamilyDomains (InhabitedSort)
open DeclarationOrder (after)

variable {Δ : List (Ty H Empty)} {env : Vocabulary N} {refer : N → Name}
    {h : Header (Names N) (params d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
    {α : Spec.AxiomPolicy} {constants : List ConstInfo}
    {l : T (Names N) (params d.uvars) level} {e : T (Names N) (params d.uvars) elimination}
    {r : T (Names N) (params d.uvars) recTy}

theorem questions (input : Input env external refer d h members)
    (ordered : (old.map Prod.fst).Nodup)
    (answers : Checked M F old d (HeaderScope.push h (env d.uvars)) (owners h)
      (enter h (Ordinary.context N d.uvars))) :
    IndexQuestions.Answered F old (IndexArticle.questions d env h) := by
  have initial := ContextualAssumptions.initial N d.uvars
  exact family ordered (initial.enter h) (IndexBindings.initial initial input.publicOnly
    input.names.written) answers

/-- All the typing of the index arguments is obtained from the type
syntheses of the family applications in the program. No separate
execution on the individual arguments is assumed. -/
theorem article [DecidableEq N] {first : N} {p : Policy} {start rest : Steps N p}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (input : Input env external refer d h members)
    (direct : ∀ q ∈ d.ctors, Pattern d q.2)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, (t.append constants).env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e r h members) :: rest))
    (answers : Checked M F (after [] start) d (HeaderScope.push h (env d.uvars)) (owners h)
      (enter h (Ordinary.context N d.uvars))) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Assignment,
      (Input env external refer (group choice d) h members ∧ ConstructorArticle.Limits d e choice) ∧
      Spec.Block.typeInfos (group choice d) false = Spec.Block.typeInfos d false ∧
      (∀ j c, Spec.Block.ctorInfo (group choice d) false j (annotate choice c) =
        Spec.Block.ctorInfo d false j c) ∧
      ∀ prior : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (headers (t.append constants) d) .safe) (group choice d) ∧
        Spec.Block.LaidOut prior (group choice d) := by
  have uniqueNames := HeaderFacts.prefix_names (old := []) (xs := start) (ys := _::rest)
    List.nodup_nil (DeclarationOrder.scoped_steps run)
  exact IndexArticle.first ready aligned unique free compatible permitted original input direct
    seed fresh separate run (questions input uniqueNames answers)

end Article

end FamilySynthesis
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
