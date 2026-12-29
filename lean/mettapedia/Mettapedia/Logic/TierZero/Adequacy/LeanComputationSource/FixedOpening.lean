module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedComparison
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedHeaders
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedReadback

/-!
# Receiving comparisons with omitted motive levels

The ordinary directory identifies definitions and their values.
For generated primitives it suffices to locate a public name at the
actual arity. The conversion entries supply its canonical signature.
Uniqueness of the authored answer identifies the type, and level
comparison then recovers the right endpoint by value.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open Files (Names)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

namespace FixedTarget

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {U : Nat} {env : Scope (Names N) Γ}
    {h : T (Names N) Γ head} {c : Name} {ls ms : List VLevel}

open CodedDerivations (Places)
open PublicDirectory (Book)

variable {D : Book N} {M : Places N} {a b : N}

open GuardedPremises (Facts)
open Articles (Judged)
open Ordinary (From)
open Files (Issued)

variable {R : CoreReadback.Book N U} {hs : Facts Judged (Names N) Γ} {locals : List LocalDecl}
    {k : T (Names N) Γ head}

open IndependentWitnesses (Entry)
open IssuedVocabulary (Preserves)
open SelectedSpine (TermAt)
open ReadbackTerms (Pair)
open ValueWords (Word reading)
open UnseenValues (headSays saying convert)
open ReadbackOrigins (Restriction)
open ReadbackGuards (Without)

variable {other : Nat} {w : TermAt N Γ} {v : T (Names N) Γ UnseenValues.value}

def Named (R : CoreReadback.Book N U) : MixedDirectory.Vocabulary N :=
  fun env h => ∃ c ls ci, Entry R.theory U R.safety c ls ls ci ∧ env.constantAt c ls = h

variable (table : MixedDirectory.Table R (reading R other) (Named R))
include table

theorem locate (path : (reading R other).path R.root env hs locals)
    (ctx : R.Context env hs locals (reading R other))
    (seen : From (Issued R.old) ⟨Γ,hs,headSays h (saying w v)⟩) :
    Named R env h := by
  rcases table.locate path ctx seen with ⟨c,ls,ci,opening⟩ | ⟨_,given⟩
  · exact ⟨c,ls,ci,opening.entry,opening.identity⟩
  · exact given

variable (root : R.root = D.scope R.places U) (ordered : (R.old.map Prod.fst).Nodup)
    (closed : EnvClosed R.theory.visible R.theory.equations)
    (names : NameSources R.names R.theory.visible R.theory.equations R.safety)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
include root ordered closed names entries

theorem interpret : ReadbackEntries.Interpret R (reading R other) := by
  intro Ω env hs locals h w v path ctx seen
  rcases table.locate path ctx seen with ⟨_,_,_,opening⟩ | ⟨rfl,c,ls,ci,entry,rfl⟩
  · refine ⟨fun _ same => (opening.constant same).adapt path ctx.distinct.left,?_⟩
    rintro b rfl
    exact opening.delta.adapt path ctx.distinct.left
  have stack := Preserves.stack (D := reading R other) path
  have layout : Layout D env := .layers (M := R.places) (U := U) (by rw [← root]; exact stack.layers)
  obtain ⟨a,z,typed,source,_⟩ := MixedHeaders.announce (R := R) closed entries stack entry
  obtain ⟨rfl,_⟩ := UniqueDeclaration.signature R.places ordered ctx.locals seen source
  obtain ⟨active,bound⟩ := names.constant entry.seen entry.safe
  have ty := (reading R other).accepts path ctx.distinct.left
    (x := ci.type.instL ls) ⟨Expr.LevelWF.instL entry.left _,(Expr.namesIn_instL R.names _ _).mpr bound,typed⟩
  refine ⟨?_,by nofun⟩
  intro k same
  obtain ⟨ms,valid,pair,form⟩ := Layout.right ctx layout entry.left same
  exact ⟨_,_,_,Word.name active entry.left (.exact rfl),Word.name active valid form,ty,
    .constDF entry.seen entry.safe entry.levels entry.left valid entry.arity pair⟩

theorem catalog : MixedDirectory.Catalog R (reading R other) where
  follows := table.follows
  heads := by
    intro Ω env hs Γ h w v path ctx seen
    obtain ⟨_,_,_,entry,key⟩ := locate table path ctx seen
    exact ⟨_,_,_,entry,(names.constant entry.seen entry.safe).1,key⟩
  interpret := interpret table root ordered closed names entries
  rows := table.families.rows
  reductions := table.classes.reductions

theorem access
    (records : ReadbackRecords.Directory R (reading R other) ∨ Without ReadbackGuards.fields R.old)
    (numbers : MixedReadback.Numbers R (reading R other))
    (texts : Restriction ReadbackOwnerGuards.strings R.old) :
    MixedReadback.Access R (reading R other) :=
  ⟨inferInstance,catalog table root ordered closed names entries,records,numbers,texts⟩

theorem recover
    (records : ReadbackRecords.Directory R (reading R other) ∨ Without ReadbackGuards.fields R.old)
    (numbers : MixedReadback.Numbers R (reading R other))
    (texts : Restriction ReadbackOwnerGuards.strings R.old)
    (path : (reading R other).path R.root env hs locals)
    (ctx : R.Context env hs locals (reading R other))
    {x y : TermAt N Γ}
    (seen : From (Issued R.old) ⟨Γ,hs,convert x y w⟩) :
    Pair U R.names R.theory R.safety env locals x y w (reading R other) :=
  (access table root ordered closed names entries records numbers texts).sound path ctx seen

end
end FixedTarget
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
