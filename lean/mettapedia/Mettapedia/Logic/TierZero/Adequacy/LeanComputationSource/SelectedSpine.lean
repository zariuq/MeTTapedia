module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermInstantiation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationJudgment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContextualAssumptions
public import Mettapedia.Languages.Lean.Spec.ApplicationSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Assembling independent answers in the authored application language

Every stage keeps its original binding context. Contributors may rely on different parts of the library, including the argument that determines the type of the next one.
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

namespace SelectedSpine

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (supplied)
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (convert sortAt)
open Files (Names Issued)
open Ordinary (From)
open DeclarationOrder (Library)
open ApplicationJudgment (Feed)
open ContextualAssumptions (Locals)
open ContextualAnswer (Selected)
open ParametricSource (objects)
open HeaderContexts (atTerm)
open LocalSyntax (Reads)
open LocalJudgments (Typed)
open ContainerInstance (substitute)
open AppliedFamily (field appAt)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old small : Library N} {M : Places N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.LocalDecl} {q : Query Judged (Names N)}

abbrev Host (N : Type) := GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))
abbrev TermAt (N : Type) (Ω : List (Ty H Empty)) := T (Names N) Ω expr

/-- Only the contributor's library must be retained. The position
of an unrelated name in the collected article is immaterial. -/
theorem reuse (keep : ∀ e ∈ small, e ∈ old) (yes : From (Issued small) q) :
    From (Issued old) q := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  refine (Ordinary.from_iff C q).mpr
    (DerivesWith.mono _ _ C (sup_le_sup_left (Lines.mono ?_) _)
      ((Ordinary.from_iff (A := Issued small) C q).mp yes))
  rintro _ ⟨e,mem,rfl⟩
  exact ⟨e,keep e mem,rfl⟩

/-- Each contribution may use its own interpretation of the program
and its own ordered sublibrary. All must answer at the same scope. -/
def Answer (old : Library N) (hs : Facts Judged (Names N) Ω) (a b t : TermAt N Ω) :=
  ∃ (F : Host N) (used : Library N), (used.map Prod.fst).Nodup ∧ (∀ e ∈ used, e ∈ old) ∧
    Selected F (Issued used) ⟨Ω,hs,convert a b t⟩

variable {a b T₁ f g : TermAt N Ω} {xs ys : List (TermAt N Ω)}

theorem Answer.grow (yes : Answer small hs a b T₁) (keep : ∀ e ∈ small, e ∈ old) :
    Answer old hs a b T₁ := by
  obtain ⟨F,used,ordered,live,h⟩ := yes
  exact ⟨F,used,ordered,fun _ m => keep _ (live _ m),h⟩

theorem Answer.derived (M : Places N) (ok : Locals hs) (yes : Answer old hs a b T₁) :
    From (Issued old) ⟨Ω,hs,convert a b T₁⟩ := by
  obtain ⟨F,used,ordered,keep,ran⟩ := yes
  exact reuse keep ((ContextualAssumptions.comparison M _ _ _
    (Files.declaresOnce M ordered) ok F).mp ran)

theorem Answer.iff_derived (M : Places N) (ok : Locals hs) (ordered : (old.map Prod.fst).Nodup) :
    Answer old hs a b T₁ ↔ From (Issued old) ⟨Ω,hs,convert a b T₁⟩ := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact ⟨Answer.derived M ok,fun yes => ⟨F,old,ordered,fun _ m => m,ContextualAnswer.run M F yes⟩⟩

/-- The receiving interpreter can select a derivation of the composed
root. It need not have supplied any of the earlier answers. -/
theorem receive (M : Places N) (ok : Locals hs) (F : Host N)
    (fn : Answer old hs f g a) (args : Feed (Answer old hs) a xs ys T₁) :
    Selected F (Issued old)
      ⟨Ω,hs,convert (Returned.indices f xs) (Returned.indices g ys) T₁⟩ :=
  ContextualAnswer.run M F (ApplicationJudgment.apply_all (pageOf logicText).derivesBy_closed
    (fn.derived M ok) (args.map fun h => h.derived M ok))

def Written (M : Places N) (D : ConstantTable.Table) (U n : Nat)
    (t : TermAt N Ω) (e : Spec.Expr) :=
  Reads D U n (atTerm M t) e

variable {A B : Spec.Expr} {body : TermAt N (expr :: Ω)} {n : Nat}

theorem Written.instantiate (result : Written M D U (n+1) body B)
    (arg : Written M D U n a A) :
    Written M D U n (substitute body a) (B.inst A) := by
  have move : atTerm M (substitute body a) =
      (atTerm M body).substituteMany (supplied 0 [atTerm M a]) :=
    TermInstantiation.encoded (coding (A := Names N) LogicRange.numbers noParameters M) body a
  rw [Written,move]
  exact LocalSyntax.Reads.supply result arg


variable {args : List Spec.Expr}

theorem Written.apps (head : Written M D U n f A) (items : List.Forall₂ (Written M D U n) xs args) :
    Written M D U n (Returned.indices f xs) (A.appN args) := by
  induction items generalizing A f with
  | nil => exact head
  | cons arg _ ih => exact ih (.app head arg)

theorem Answer.comparison (supply : OrdinaryLibrary.Supplies M D old)
    (locals : Locals hs)
    (ctx : LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs))
    (ok : Answer old hs a b T₁) :
    LocalJudgments.Comparison D U Γ (atTerm M a) (atTerm M b) (atTerm M T₁) :=
  OrdinaryLibrary.comparison M supply (ok.derived M locals) ctx

/-- At every intermediate step we recover actual Lean expressions.
The next result type is instantiated at precisely the left input.
Conversion is retained as a distinct operation in the target spine. -/
theorem reference (supply : OrdinaryLibrary.Supplies M D old)
    (locals : Locals hs)
    (ctx : LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs))
    (start : Written M D U Γ.length a A)
    (steps : Feed (Answer old hs) a xs ys T₁) :
    ∃ us vs T₂, List.Forall₂ (Written M D U Γ.length) xs us ∧
      List.Forall₂ (Written M D U Γ.length) ys vs ∧ Written M D U Γ.length T₁ T₂ ∧
      Spec.ApplicationSpine (Typed D U Γ) A us vs T₂ := by
  induction steps generalizing A with
  | stop => exact ⟨_,_,_,.nil,.nil,start,.nil⟩
  | @pass A₀ body x y xs ys t yes _ ih =>
    obtain ⟨P,Q,rfl,left,right⟩ := LocalSyntax.Reads.product start
    obtain ⟨u,v,domain,ru,rv,rd,typed⟩ := yes.comparison supply locals ctx
    obtain rfl := rd.unique left
    have rb : Written M D U (Γ.length+1) body Q := right
    obtain ⟨us,vs,U',ux,vy,done,tail⟩ := ih (rb.instantiate (a := x) ru)
    exact ⟨_,_,_,.cons ru ux,.cons rv vy,done,.arg typed tail⟩
  | change yes _ ih =>
    obtain ⟨X,Y,w,rx,ry,_,_,typed⟩ :=
      LocalJudgments.Comparison.at_sort (yes.comparison supply locals ctx)
    obtain rfl := rx.unique start
    obtain ⟨us,vs,U',ux,vy,done,tail⟩ := ih ry
    exact ⟨us,vs,U',ux,vy,done,.convert typed tail⟩


theorem Written.unique (left : Written M D U n a A) (right : Written M D U n a B) : A = B :=
  LocalSyntax.Reads.unique left right

theorem same_inputs {xs : List (TermAt N Ω)} {us vs : List Spec.Expr}
    (left : List.Forall₂ (Written M D U n) xs us) (right : List.Forall₂ (Written M D U n) xs vs) :
    us = vs := by
  induction left generalizing vs with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons k ks => exact congrArg₂ List.cons (h.unique k) (ih ks)

open _root_.Lean (DefinitionSafety)

variable {t : Spec.Revision.Theory} {s : DefinitionSafety} {u v target : Spec.Expr} {us vs : List Spec.Expr}

/-- The head, arguments and target are read from the contributions.
No reference typings are part of the input. All intervening type
changes have to come from selected comparisons at sorts. -/
theorem matched (supply : OrdinaryLibrary.Supplies M D old)
    (locals : Locals hs)
    (ctx : LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs))
    (available : ConstantTable.Available D t s)
    (left : Written M D U Γ.length f u) (right : Written M D U Γ.length g v)
    (input : List.Forall₂ (Written M D U Γ.length) xs us)
    (other : List.Forall₂ (Written M D U Γ.length) ys vs)
    (expected : Written M D U Γ.length T₁ target)
    (fn : Answer old hs f g a) (steps : Feed (Answer old hs) a xs ys T₁) :
    ∃ B, Written M D U Γ.length a B ∧ Spec.Revision.Derives t U s Γ u v B ∧
      Spec.ApplicationSpine (Spec.Revision.Derives t U s Γ) B us vs target := by
  obtain ⟨_,_,type,l,r,read,typed⟩ := fn.comparison supply locals ctx
  rw [← left.unique l,← right.unique r] at typed
  obtain ⟨_,_,_,x,y,out,trail⟩ := reference supply locals ctx read steps
  rw [same_inputs input x,same_inputs other y,expected.unique out]
  exact ⟨type,read,typed t s available,trail.map fun h => h t s available⟩

/-- An independent route checks the assembled comparison in the
original logic as one question. It has the same typed result as the
spine reconstructed one argument at a time. -/
theorem whole (supply : OrdinaryLibrary.Supplies M D old)
    (locals : Locals hs)
    (ctx : LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs))
    (available : ConstantTable.Available D t s)
    (left : Written M D U Γ.length f u) (right : Written M D U Γ.length g v)
    (input : List.Forall₂ (Written M D U Γ.length) xs us)
    (other : List.Forall₂ (Written M D U Γ.length) ys vs)
    (expected : Written M D U Γ.length T₁ target)
    (fn : Answer old hs f g a) (steps : Feed (Answer old hs) a xs ys T₁) :
    Spec.Revision.Derives t U s Γ (u.appN us) (v.appN vs) target := by
  have root := ApplicationJudgment.apply_all (pageOf logicText).derivesBy_closed (fn.derived M locals)
    (steps.map fun h => h.derived M locals)
  have read := OrdinaryLibrary.comparison M supply root ctx
  exact read.at_terms (left.apps input) (right.apps other) expected t s available

theorem both (supply : OrdinaryLibrary.Supplies M D old)
    (locals : Locals hs)
    (ctx : LocalJudgments.Context D U Γ (LevelAgreement.written noParameters M hs))
    (available : ConstantTable.Available D t s)
    (closed : Spec.EnvClosed t.visible t.equations)
    (left : Written M D U Γ.length f u) (right : Written M D U Γ.length g v)
    (input : List.Forall₂ (Written M D U Γ.length) xs us)
    (other : List.Forall₂ (Written M D U Γ.length) ys vs)
    (expected : Written M D U Γ.length T₁ target)
    (fn : Answer old hs f g a) (steps : Feed (Answer old hs) a xs ys T₁) :
    (∀ F : Host N, Selected F (Issued old)
      ⟨Ω,hs,convert (Returned.indices f xs) (Returned.indices g ys) T₁⟩) ∧
    Spec.TypedDefEq true t.guard t.visible t.equations U s Γ (u.appN us) (v.appN vs) target := by
  obtain ⟨_,_,head,args⟩ := matched supply locals ctx available left right input other expected fn steps
  exact ⟨fun F => receive M locals F fn steps,
    (args.map (fun h => h.forget (fun _ => closed))).apply (head.forget (fun _ => closed))⟩

end SelectedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
