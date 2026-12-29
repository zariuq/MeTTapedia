module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDeclaration
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An ordinary file determines its open conversion theory

Each new declaration is identified by its syntax and its two names.
The stored theorem keeps the proof. Only the visible entry hides it.
Preservation of the correspondence does not require the file to have
passed either checker.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert saying proved defined hidden assumed)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Compared Aligned)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension)
open IndependentWitnesses (Piece)
open ArticleEncoding (Vocabulary Emits)
open LevelTransport (publish)
open _root_.Lean (Name)

open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct Exact)
open ReadbackOrdinary (Link)
open CoreReadback (Book)
open Spec (Env)

namespace OrdinaryPrefix

noncomputable section

variable {N : Type} {M : Places N} {U : Nat} {old : Library N} {d : Directory N}
    {refer : N → Name} {t : Theory} {ci : ConstInfo} {a : N} {S : Files.Says N}

def active (d : Directory N) (refer : N → Name) (c : Name) := refer (d.names c) = c

abbrev printed (M : Places N) (d : Directory N) (refer : N → Name) :=
  Emits (environment M d) d.names refer

def book (M : Places N) (d : Directory N) (refer : N → Name)
    (old : Library N) (t : Theory) (U : Nat) : Book N U :=
  ⟨M,active d refer,t,.safe,environment M d U,old,.scoped⟩

theorem distinct (d : Directory N) (refer : N → Name)
    (fields : ∀ c e, active d refer c → active d refer e → d.fields c = d.fields e → c = e) :
    Distinct d (active d refer) where
  name _ _ left right eq := left.symm.trans ((congrArg refer eq).trans right)
  field := fields

structure Line (M : Places N) (d : Directory N) (refer : N → Name)
    (a : N) (S : Files.Says N) (ci : ConstInfo) : Prop where
  label : d.names ci.name = a
  name : refer a = ci.name
  emitted : printed M d refer ci S

theorem Line.activeAt (line : Line M d refer a S ci) : active d refer ci.name := by
  rw [active,line.label,line.name]

theorem Line.visible (line : Line M d refer a S ci) (visible : t.revision = .v438)
    (hit : t.env.lookup ci.name = some ci) (U : Nat) :
    Link (book M d refer old t U) d a S ci.name ci.hideProof := by
  have found : t.visible.lookup ci.name = some ci.hideProof := by
    rw [Theory.visible,visible]
    exact Env.lookup_hideProofs hit
  have live := line.activeAt
  obtain ⟨label,_,printedAt⟩ := line
  cases printedAt with
  | definition ty val =>
    exact ⟨label,live,found,⟨by nofun,by nofun⟩,ty.levels,ty.names,
      _,_,rfl,ty.word,.transparent rfl val.levels val.names val.word⟩
  | opaqueValue ty val =>
    exact ⟨label,live,found,⟨by nofun,by nofun⟩,ty.levels,ty.names,
      _,_,rfl,ty.word,.sealed rfl (.hidden _)⟩
  | proof ty val =>
    exact ⟨label,live,found,⟨by nofun,by nofun⟩,ty.levels,ty.names,
      _,_,rfl,ty.word,.sealed rfl (.proved _)⟩
  | assumption ty =>
    exact ⟨label,live,found,⟨by nofun,by nofun⟩,ty.levels,ty.names,
      _,_,rfl,ty.word,.sealed rfl .assumed⟩

structure Prefix (M : Places N) (d : Directory N) (refer : N → Name)
    (old : Library N) (t : Theory) : Prop where
  revision : t.revision = .v438
  noLaw : ∀ o df, ¬ t.registered o df
  noFields : ∀ c, t.index c = none
  ordered : (old.map Prod.fst).Nodup
  issued : ∀ a S, (a,S) ∈ old →
    ∃ ci, t.env.lookup ci.name = some ci ∧ Line M d refer a S ci
  records : ∀ c ci, t.env.lookup c = some ci →
    ci.name = c ∧ ∃ a S, (a,S) ∈ old ∧ Line M d refer a S ci

theorem initial : Prefix M d refer [] .empty where
  revision := rfl
  noLaw _ _ h := h
  noFields _ := rfl
  ordered := .nil
  issued := by intro _ _ hit; cases hit
  records := by intro _ _ hit; cases hit

theorem Prefix.fresh (before : Prefix M d refer old t) (line : Line M d refer a S ci) :
    a ∉ old.map Prod.fst ↔ t.env.lookup ci.name = none := by
  constructor
  · intro new
    cases hit : t.env.lookup ci.name with
    | none => rfl
    | some prev =>
      obtain ⟨name,b,K,present,prior⟩ := before.records _ _ hit
      have same : b = a := prior.label.symm.trans ((congrArg d.names name).trans line.label)
      exact (new (List.mem_map.mpr ⟨_,present,same⟩)).elim
  · rintro vacant mem
    obtain ⟨⟨b,K⟩,present,eq⟩ := List.mem_map.mp mem
    obtain ⟨prev,hit,prior⟩ := before.issued _ _ present
    have same : prev.name = ci.name := prior.name.symm.trans ((congrArg refer eq).trans line.name)
    rw [same,vacant] at hit
    cases hit

theorem Prefix.publish (before : Prefix M d refer old t) (line : Line M d refer a S ci)
    (fresh : a ∉ old.map Prod.fst) :
    Prefix M d refer ((a,S)::old) (t.append [ci]) where
  revision := before.revision
  noLaw := before.noLaw
  noFields := before.noFields
  ordered := List.nodup_cons.mpr ⟨fresh,before.ordered⟩
  issued i word h := by
    rcases List.mem_cons.mp h with eq | prior
    · cases eq
      exact ⟨ci,Env.lookup_extend_self _ _,line⟩
    obtain ⟨k,found,entry⟩ := before.issued _ _ prior
    exact ⟨k,(Spec.OrdinaryHistory.growth ((before.fresh line).mp fresh)).names.lookup found,entry⟩
  records c x seen := by
    change (t.env.extend ci).lookup c = some x at seen
    by_cases same : c = ci.name
    · rw [same,Env.lookup_extend_self] at seen
      cases Option.some.inj seen
      exact ⟨same.symm,a,S,List.mem_cons_self,line⟩
    rw [Env.lookup_extend_ne _ _ same] at seen
    obtain ⟨name,i,word,h,entry⟩ := before.records _ _ seen
    exact ⟨name,i,word,List.mem_cons_of_mem _ h,entry⟩

theorem Prefix.matching (before : Prefix M d refer old t) {c : Name}
    (seen : t.visible.lookup c = some ci) :
    ∃ raw : ConstInfo, ∃ a S, raw.name = c ∧ raw.hideProof = ci ∧ t.env.lookup raw.name = some raw ∧
      (a,S) ∈ old ∧ Line M d refer a S raw := by
  rw [Theory.visible,before.revision] at seen
  change (t.env.lookup c).map ConstInfo.hideProof = some ci at seen
  obtain ⟨raw,hit,display⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨name,a,S,here,line⟩ := before.records _ _ hit
  exact ⟨raw,a,S,name,display,by rw [name,hit],here,line⟩

theorem Prefix.exactBook (before : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (U : Nat) : Exact (book M d refer old t U) d where
  vocabulary := rfl
  contexts := rfl
  issued := by
    intro b K hit
    obtain ⟨entry,visible,line⟩ := before.issued _ _ hit
    exact ⟨_,_,line.visible before.revision visible U⟩
  ordered := before.ordered
  distinct := labels
  represents := by
    intro c ci found _ _
    obtain ⟨raw,b,K,name,display,hit,there,line⟩ := before.matching found
    subst c ci
    exact ⟨b,K,there,line.visible before.revision hit U⟩
  laws := by
    rintro df ⟨o,h,_⟩
    exact before.noLaw o df h
  fields := by
    intro c
    change t.allow _ _ = false ∧ t.allow _ _ = false
    rw [Theory.allow,Theory.allow,before.revision,before.noFields]
    exact ⟨rfl,rfl⟩
  numbers := by
    intro found
    obtain ⟨raw,_,_,_,display,_,_,line⟩ := before.matching found
    cases line.emitted <;> cases display
  strings := by
    intro rev
    exact (by cases before.revision.symm.trans rev)

end
end OrdinaryPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
