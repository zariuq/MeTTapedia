module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantArity
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Exact public head questions in a mixed library

The entry gives the printed type at the external name. Uniqueness
of the source declaration fixes the same written type after an
arbitrary local extension. No inversion of products or arithmetic
comparisons is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.Lean.Spec
open CodedDerivations
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open Articles (Judged J)
open UnseenValues (expr head saying headSays sameHead)
open Files (Names Issued)
open Ordinary (From context)
open CoreReadback (Book)
open IssuedVocabulary (Stack Preserves)
open GuardedPremises (Facts)
open FieldIndices (Scope)
open SelectedSpine (TermAt Host)
open IndependentWitnesses (Entry)
open Elimination (under)
open _root_.Lean (Name)
open Lean4Lean (VLevel)

namespace MixedHeaders

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {D : ReadbackScope.Reader N U R.names} {n : Name} {ls ms : List VLevel} {ci : ConstInfo}
    {h k : T (Names N) Ω head} {w : TermAt N Ω}

variable (closed : EnvClosed R.theory.visible R.theory.equations)
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
include closed entries

theorem announce (stack : Stack R.root env hs) (entry : Entry R.theory U R.safety n ls ms ci) :
    ∃ a v, env.write (ci.type.instL ls) = some a ∧
      From (Issued R.old) ⟨Ω,hs,headSays (env.constantAt n ls) (saying a v)⟩ ∧
      From (Issued R.old) ⟨Ω,hs,sameHead (env.constantAt n ls) (env.constantAt n ms)⟩ := by
  induction stack with
  | start =>
    obtain ⟨a,v,typed,source,same⟩ := entries.signatures entry
    have locals := ContextualAssumptions.initial N U
    exact ⟨a,v,typed,source.read R.places locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl),
      same.read R.places locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)⟩
  | @push _ e _ _ _ keep ih =>
    obtain ⟨a,v,typed,source,same⟩ := ih
    have bounded := (closed.type_closed entry.seen).instL ls
    have moved := ScopeShift.push_write e (ci.type.instL ls)
    rw [bounded.liftN_eq (Nat.zero_le _),typed,Option.map_some] at moved
    exact ⟨under a,under v,moved,Substitutive.more (MixedTransport.move R.old)
      (Substitutive.weaken (MixedTransport.move R.old) [expr] source) (fun _ m => keep m),
      Substitutive.more (MixedTransport.move R.old)
        (Substitutive.weaken (MixedTransport.move R.old) [expr] same) (fun _ m => keep m)⟩

variable (table : MixedDirectory.Table R D) (catalog : MixedDirectory.Catalog R D)
    (ordered : (R.old.map Prod.fst).Nodup)
    (path : D.path R.root env hs Γ) (ctx : R.Context env hs Γ D)
include ordered path ctx

include catalog in
theorem header :
    (∃ v, From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩) ↔
      ∃ name levels info, Entry R.theory U R.safety name levels levels info ∧ R.names name ∧
        env.constantAt name levels = h ∧ env.write (info.type.instL levels) = some w := by
  let _ := catalog.follows
  have stack := Preserves.stack (D := D) path
  constructor
  · rintro ⟨v,seen⟩
    obtain ⟨name,levels,info,entry,active,key⟩ := catalog.heads path ctx seen
    obtain ⟨a,z,typed,other,_⟩ := announce closed entries stack entry
    rw [key] at other
    obtain ⟨rfl,_⟩ := UniqueDeclaration.signature R.places ordered ctx.locals seen other
    exact ⟨name,levels,info,entry,active,key,typed⟩
  · rintro ⟨_,_,_,entry,_,rfl,print⟩
    obtain ⟨a,z,typed,seen,_⟩ := announce closed entries stack entry
    obtain rfl := Option.some.inj (typed.symm.trans print)
    exact ⟨z,seen⟩

include table in
theorem paired :
    (∃ v, From (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩) ∧
      From (Issued R.old) ⟨Ω,hs,sameHead h k⟩ ↔
      ∃ name left right info, Entry R.theory U R.safety name left right info ∧ R.names name ∧
        env.constantAt name left = h ∧ env.constantAt name right = k ∧
        env.write (info.type.instL left) = some w := by
  let _ := table.follows
  have stack := Preserves.stack (D := D) path
  constructor
  · rintro ⟨⟨v,seen⟩,same⟩
    obtain ⟨name,left,info,opening⟩ := table.entries ordered entries path ctx seen
    obtain ⟨right,wf,eq,other⟩ := opening.levels same
    have entry : Entry R.theory U R.safety name left right info :=
      ⟨opening.entry.seen,opening.entry.safe,opening.entry.levels,opening.entry.left,wf,opening.entry.arity,eq⟩
    obtain ⟨_,_,typed,copy,_⟩ := announce closed entries stack entry
    rw [opening.identity] at copy
    obtain ⟨rfl,_⟩ := UniqueDeclaration.signature R.places ordered ctx.locals seen copy
    exact ⟨name,left,right,info,entry,opening.active,opening.identity,other,typed⟩
  · rintro ⟨_,_,_,_,entry,_,rfl,rfl,print⟩
    obtain ⟨_,v,typed,seen,same⟩ := announce closed entries stack entry
    obtain rfl := Option.some.inj (typed.symm.trans print)
    exact ⟨⟨v,seen⟩,same⟩

omit closed entries path ordered ctx in
theorem selected {old : DeclarationOrder.Library N} (M : Places N)
    (distinct : (old.map Prod.fst).Nodup) (F : Host N) {q : J (Names N) Ω}
    (locals : ContextualAssumptions.Locals hs)
    (position : ContextualAnswer.position ⟨Ω,hs,q⟩ < LogicRange.judgmentCount)
    (part : aboutArticles (ContextualAnswer.position ⟨Ω,hs,q⟩) = false) :
    ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,q⟩ ↔ From (Issued old) ⟨Ω,hs,q⟩ :=
  ⟨fun answer => MixedAnswers.Observation.read M locals position part
    ⟨F,old,distinct,fun _ h => h,answer⟩,ContextualAnswer.run M F⟩

include table in
theorem selected_pair (F : Host N) :
    (∃ v, ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,headSays h (saying w v)⟩) ∧
      ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,sameHead h k⟩ ↔
      ∃ name left right info, Entry R.theory U R.safety name left right info ∧ R.names name ∧
        env.constantAt name left = h ∧ env.constantAt name right = k ∧
        env.write (info.type.instL left) = some w :=
  (and_congr (exists_congr fun _ =>
    selected R.places ordered F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
      (selected R.places ordered F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))).trans
        (paired closed entries table ordered path ctx)

include catalog

theorem signature (F : Host N) (active : R.names n) (wf : ∀ l ∈ ls, l.WF U) :
    (∃ v, ContextualAnswer.Selected F (Issued R.old)
      ⟨Ω,hs,headSays (env.constantAt n ls) (saying w v)⟩) ↔
      ∃ ci, Entry R.theory U R.safety n ls ls ci ∧ env.write (ci.type.instL ls) = some w := by
  refine Iff.trans (exists_congr fun _ =>
    selected R.places ordered F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)) ?_
  rw [header closed entries catalog ordered path ctx]
  constructor
  · rintro ⟨name,levels,info,entry,used,key,printed⟩
    obtain ⟨rfl,rfl⟩ := ctx.distinct.name _ _ _ _ used active entry.left wf key
    exact ⟨info,entry,printed⟩
  · rintro ⟨info,entry,printed⟩
    exact ⟨_,_,_,entry,active,rfl,printed⟩

omit closed in
theorem available {p : AxiomPolicy} (F : Host N) (safe : R.safety = .safe)
    (mode : R.rule = .introduced) (run : Revision.History p R.theory)
    (active : R.names n) (wf : ∀ l ∈ ls, l.WF U) :
    (∃ a v, ContextualAnswer.Selected F (Issued R.old)
      ⟨Ω,hs,headSays (env.constantAt n ls) (saying a v)⟩) ↔
      ∃ y T, Revision.Derives R.theory U .safe Γ (.const n ls) y T := by
  have issued := ctx.entered
  rw [mode,safe] at issued
  have closed := run.valid.hidden
  rw [ConstantArity.available run issued,← safe]
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨ci,entry,_⟩ := (signature closed entries catalog ordered path ctx F active wf).mp yes
    exact ⟨ci,entry⟩
  · rintro ⟨ci,entry⟩
    let _ := catalog.follows
    obtain ⟨a,_,printed,_⟩ := announce closed entries (Preserves.stack (D := D) path) entry
    exact ⟨a,(signature closed entries catalog ordered path ctx F active wf).mpr ⟨_,entry,printed⟩⟩

end
end MixedHeaders
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
