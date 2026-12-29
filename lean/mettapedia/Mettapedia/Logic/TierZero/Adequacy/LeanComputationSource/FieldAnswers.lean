module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierPublication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Selected sort witnesses of constructor domains

A singleton proposition may expose the universe of one of its fields through the permitted eliminator. Keep the sort answer of that occurrence until the permission has been reconstructed.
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

namespace FieldAnswers

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open HeaderContexts (Supports atTerm)
open ContextualAssumptions (Locals)
open ContextualAnswer (Selected)
open UnseenValues (convert sortAt)
open Determined (Telescope)
open Elimination (inside)
open ConstructorTelescope (Domains Formed Spelling)
open ConstructorRecovery (Corresponds)
open Spec (Revision InductDecl)
open Spec.ConstructorEvidence (Row)
open Spec.FamilyAssignment (Source headers)
open LocalSyntax (universeAt)
open Lean4Lean (VLevel)

variable {N : Type} {M : Places N} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {old : DeclarationOrder.Library N}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {D : ConstantTable.Table} {d : InductDecl} {t : Revision.Theory} {Γ : List Spec.Expr}
    {k : Nat} {τ : Telescope (Names N) Ω} {fields : List Spec.Field}
    {cells : Domains} {indices : List Spec.Expr} {w : VLevel}

/-- A field answer remembers the actual level selected for the displayed
domain. The level is read at the current expression depth. -/
inductive Recorded (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N) :
    {Ω : List (Ty H Empty)} → Nat → Facts Judged (Names N) Ω →
      Telescope (Names N) Ω → List VLevel → Prop where
  | result {Ω n hs is} : Recorded M F old (Ω := Ω) n hs (.result is) []
  | next {Ω n hs a rest u us} {s : T (Names N) Ω level} :
      atTerm M s = universeAt n u →
      Selected F (Issued old) ⟨Ω,hs,convert a a (sortAt noSorts s)⟩ →
      Recorded M F old (n+1) (inside hs a) rest us →
      Recorded M F old n hs (.add a rest) (u::us)

def Bound (v : VLevel) (fs : List Spec.Field) :=
  ∀ f ∈ fs, v ≈ VLevel.zero ∨ f.level ≤ v

/-- The selected sorts replace the anonymous witnesses in the first
reading. Field types are compared by their scoped syntax. This requires
no uniqueness of typing, even when the displayed domain reduces. -/
theorem read (supply : OrdinaryLibrary.Supplies M D old)
    (ordered : (old.map Prod.fst).Nodup) (localFacts : Locals hs)
    (ctx : Supports M D d.uvars Γ hs)
    (spelled : Spelling M D d.uvars w Γ.length τ cells indices)
    (fieldsAt : Corresponds D d w k fields cells) (safe : Bound d.resultLevel fields)
    (answers : Recorded M F old Γ.length hs τ (fields.map Spec.Field.level)) :
    ∃ ys, Corresponds D d d.resultLevel k fields ys ∧ ConstructorTelescope.Formed D d.uvars Γ ys ∧
      ys.map Prod.snd = fields.map Spec.Field.level := by
  induction fieldsAt generalizing Ω Γ with
  | empty => exact ⟨[],.empty,trivial,rfl⟩
  | @next k f fs u x rest domain wf valid previous _ ih =>
    cases spelled with
    | add value _ _ tail =>
      cases answers with
      | @next _ _ _ _ _ _ _ s lev chosen more =>
        have asked := (ContextualAssumptions.comparison M _ _ _
          (Files.declaresOnce M ordered) localFacts F).mp chosen
        obtain ⟨y,v,readY,good,encoded,typing⟩ := HeaderContexts.type_of M supply ctx asked
        have same := readY.unique value
        subst y
        have equal := LocalSyntax.universe_injective (encoded.symm.trans lev)
        subst v
        obtain ⟨ys,history,formed,agree⟩ :=
          ih (Γ := x::Γ) (localFacts.inside _) (HeaderContexts.bind M ctx value) tail
            (fun g m => safe g (List.mem_cons_of_mem _ m)) more
        exact ⟨_,.next domain good (safe f List.mem_cons_self) previous history,
          ⟨typing,formed⟩,congrArg (f.level :: ·) agree⟩


open ArticleEncoding (Vocabulary Faithful)
open HeaderScope (owners)
open FormationSpine (enter Header)
open ConstructorArticle (Input Printed)
open PublicFormationSource (slots)
open _root_.Lean (Name)

variable {Δ : List (Ty H Empty)} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {h : Header (Names N) (params d.uvars) Δ}
    {members : List (InductiveFiles.Family (Names N) Δ)}
    {i : Nat} {c : Spec.Constructor} {us : List VLevel}

/-- These queries use the exact telescope that displays the input.
Only domain sorts are requested, never a proof of admissibility of
the recursor or of a reference typing judgment. -/
def Asked (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (old : DeclarationOrder.Library N)
    (env : Vocabulary N) (d : InductDecl) (h : Header (Names N) (params d.uvars) Δ) :=
  ∀ c ∈ d.ctors, Bound d.resultLevel c.2.fields ∧
    ∃ τ, ScopedConstructors.readFields c.2.ret (HeaderScope.push h (env d.uvars))
      (owners h) c.2.fields = some τ ∧
      Recorded M F old (ConstructorPositions.depth d 0)
        (enter h (Ordinary.context N d.uvars)) τ (c.2.fields.map Spec.Field.level)

theorem at_row (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (ordered : (old.map Prod.fst).Nodup)
    (given : Input env external refer d h members)
    (src : Source t d)
    (ctx : Supports M D d.uvars (slots d).reverse (enter h (Ordinary.context N d.uvars)))
    (member : (i,c) ∈ d.ctors) (printed : Printed M D env d h c)
    (run : Asked M F old env d h) (typed : Row (headers t d) d i c us) :
    Row (headers t d) d i c (c.fields.map Spec.Field.level) := by
  obtain ⟨τ,v,cells,ys,encoded,words⟩ := printed
  obtain ⟨bounds,actual,view,answer⟩ := run _ member
  obtain rfl := Option.some.inj (view.symm.trans encoded)
  have layout := ConstructorPositions.initial (aligned d.uvars) given.publicOnly given.names.written
  have refs := fun f m => ConstructorArticle.external_field world (given.fields _ member f m)
  have args := fun arg m => OrdinaryTerms.supported M world
    (given.indices _ member arg m).1 (given.indices _ member arg m).2
  obtain ⟨domains,_,_⟩ := ConstructorRecovery.recover layout refs args encoded words
  rw [← ConstructorArticle.depth given] at words answer
  obtain ⟨_,chosen,formed,agree⟩ := read world.supply ordered
    ((ContextualAssumptions.initial N d.uvars).enter h) ctx words domains bounds answer
  refine ⟨typed.position,?_,typed.clean,typed.output⟩
  rw [← agree]
  exact ConstructorTyping.fields world.reference src (before := []) rfl chosen rfl formed


open OriginalArticle (Steps)
open DeclarationOrder (after)
open Articles (Policy)
open Spec (AxiomPolicy ConstInfo ProjGuardPolicy Env EnvClosed)
open Spec.Revision.Layout (Request Verified)
open Spec.ConstructorFormation (Pattern)
open Spec.FamilyDomains (InhabitedSort)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open EarlierPublication (Records)

section

variable [DecidableEq N] {first : N} {p : Policy} {start rest : Steps N p}
    {α : AxiomPolicy} {constants : List ConstInfo} {l : T (Names N) (params d.uvars) level}
    {e : T (Names N) (params d.uvars) elimination} {r : T (Names N) (params d.uvars) recTy}

/-- When all field sorts have been retained the original block is
formed with those exact sorts. This statement also covers a singleton
in Prop whose elimination depends on the fields. -/
theorem formation
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (given : Input env external refer d h members)
    (direct : ∀ q ∈ d.ctors, Pattern d q.2)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, (t.append constants).env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e r h members) :: rest))
    (indices : FirstPublication.Evidence M F env p start d h)
    (sorts : Asked M F (after [] start) env d h) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
      ∀ prior, Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
        (Revision.familyJ (headers (t.append constants) d) .safe) d ∧
        Spec.Block.LaidOut prior d := by
  obtain ⟨seq,src,rows,D,world,ctx,printed⟩ := ConstructorArticle.first_group ready aligned unique free
    compatible permitted original given seed fresh separate run
  have ordered := HeaderFacts.prefix_names (old := []) (xs := start) (ys := _::rest)
    List.nodup_nil (DeclarationOrder.scoped_steps run)
  refine ⟨seq,fun prior => ?_⟩
  rw [Revision.Layout.Formation.ordinary _ given.publicOnly]
  refine Spec.ConstructorFormation.block src given.names.positive ?_ direct ?_ prior
  · intro q mem
    obtain ⟨_,row,_⟩ := rows q mem
    exact at_row aligned world ordered given src ctx mem (printed q mem) sorts row
  · intro q mem
    rcases indices with unindexed | synth
    · exact unindexed.row _ mem
    exact IndexArticle.at_row aligned world ordered given src ctx mem (direct q mem) (printed q mem)
      (FamilySynthesis.questions given ordered synth)

end

section

variable {block : Request} {E : Env} {eqs : Spec.Equation → Prop} {pg : ProjGuardPolicy}
    {α : AxiomPolicy} {constants : List ConstInfo} {first : N} {p : Policy}
    {header : Header (Names N) (params block.d.uvars) Δ}
    {l : T (Names N) (params block.d.uvars) level} {recursion : T (Names N) (params block.d.uvars) recTy}
    {e : T (Names N) (params block.d.uvars) elimination}

/-- Earlier record agreement using the observed field sorts. The
original recursor records and every original equation are retained.
The shape and name conditions inspect the input records alone. -/
theorem earlier [DecidableEq N] {start rest : Steps N p}
    (ready : Spec.OrdinaryProducts.Ready (.legacy pg E eqs))
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, E.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (input : Input env external refer block.d header members)
    (direct : ∀ q ∈ block.d.ctors, Pattern block.d q.2)
    (seed : 1 < block.d.norig →
      InhabitedSort ((Revision.Theory.legacy pg E eqs).append constants)
        .safe block.d.uvars block.d.params.reverse block.d.resultLevel)
    (raw : Records (constants.foldl Env.extend E) block)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e recursion header members) :: rest))
    (indices : FirstPublication.Evidence M F env p start block.d header)
    (sorts : Asked M F (after [] start) env block.d header) :
    let prior := constants.foldl Env.extend E
    Verified .v436 pg α prior eqs block ∧
    Spec.TypedEnvExt true pg α (E,eqs)
      (block.after prior,fun df => eqs df ∨ df ∈ Spec.Block.blockEqns block.d false) := by
  have heads := Revision.HeaderStage.subset raw.shape
  rw [raw.safe] at heads
  obtain ⟨seq,formed⟩ := formation ready aligned unique free compatible permitted original input direct seed
    (fun ci m => raw.fresh ci (heads.subset m)) (raw.distinct.sublist (heads.map ConstInfo.name))
    run indices sorts
  have closed : EnvClosed (constants.foldl Env.extend E) eqs := by
    have ok := (ready.sequence seq).closed
    change EnvClosed (constants.foldl Env.extend E)
      (Revision.Theory.legacy pg (constants.foldl Env.extend E) eqs).equations at ok
    rwa [Revision.Theory.legacy_equations] at ok
  have yes : Verified .v436 pg α (constants.foldl Env.extend E) eqs block := by
    have safe : block.safety = .safe := by simp [Request.safety,raw.safe]
    refine Spec.RecursorFormation.earlier closed raw.shape ?_ raw.fresh raw.distinct raw.reserved ?_ ?_
    · intro risk
      exact (Bool.false_ne_true (raw.safe.symm.trans risk)).elim
    · rw [safe,raw.safe]
      exact (formed _).1
    · rw [safe]
      exact (formed _).2
  refine ⟨yes,.step (Spec.OrdinaryHistory.earlier seq) ?_⟩
  have step := yes.legacy
  rwa [raw.safe] at step

end

end FieldAnswers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
