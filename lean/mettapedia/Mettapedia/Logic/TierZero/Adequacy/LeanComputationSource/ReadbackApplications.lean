module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackWalk
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering a constructor's arguments and its extensional form

An argument judgment fixes a position after the supplied base,
including when arguments repeat. Read the actual application spine
from the right, stopping exactly at that base. For extensionality
the actual rebuilt term is pinned down by the constructor telescope.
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
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Spec.ProjectionWalk (Parameters Select fields)
open Spec.Check (StructRec)
open ProjectionInputs (project)
open FieldIndices.Scope (position)
open ConstructorLookup (pos)
open RecordEta (typeOf)
open ProjectionTrace (Walk)

open Spec.ProjectionWalk (Through Guard)
open RecordEta (expansion)
open FieldArguments (argumentAt)
open RecordRebuild (rebuilt)
open ConstructorLookup (first)

namespace ReadbackApplications

noncomputable section

variable {N : Type} {U i j : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {old : Library N} {owner ctor : Name} {r : StructRec} {ls : List VLevel}
    {x y A B C S : Expr} {ps is ds xs ys : List Expr}
    {a b w v z : TermAt N Ω} {words : List (TermAt N Ω)}

open ReadbackScope (Structural)

variable {D : ReadbackScope.Reader N U P} [Structural D]

theorem spine (separate : Separates U P P env env) (base : D.term env b B)
    (term : D.term env (FieldSpine.spine b words) x) :
    ∃ args, x = B.appN args ∧ List.Forall₂ (D.term env) words args := by
  induction words using List.reverseRecOn generalizing x with
  | nil => exact ⟨[],D.unique term base separate,.nil⟩
  | append_singleton earlier w ih =>
    rw [FieldSpine.snoc] at term
    obtain ⟨_,value,rfl,fn,val⟩ := Structural.parts (D := D) separate.left term
    obtain ⟨args,rfl,read⟩ := ih fn
    exact ⟨args ++ [value],by rw [Expr.appN_append]; rfl,List.rel_append read (.cons val .nil)⟩

omit [Structural D] in
theorem at_index (read : List.Forall₂ (D.term env) words xs)
    (hit : words[i]? = some v) : ∃ value, xs[i]? = some value ∧ D.term env v value := by
  induction read generalizing i with
  | nil => simp at hit
  | cons word _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,word⟩
    | succ i => exact ih hit

theorem pick (locals : Locals hs) (separate : Separates U P P env env)
    (base : D.term env b B) (term : D.term env a x)
    (pick : From (Issued old) ⟨Ω,hs,argumentAt noSorts b a (position i) v⟩) :
    ∃ args value, x = B.appN args ∧ args[i]? = some value ∧ D.term env v value := by
  have clean : ∀ j, Issued old j → FieldSpine.Separated j := by
    rintro _ ⟨_,_,rfl⟩
    constructor <;> nofun
  have quiet : ∀ j ∈ hs, FieldSpine.Separated j := by
    intro j h
    cases locals _ h <;> constructor <;> nofun
  obtain ⟨before,after,rfl,index⟩ := FieldSpine.picked clean quiet pick
  obtain rfl := ProjectionTrace.positions index
  obtain ⟨args,out,read⟩ := spine separate base term
  obtain ⟨value,atSlot,found⟩ := at_index (i := before.length) (v := v) read
    (by rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl)
  exact ⟨args,value,out,atSlot,found⟩

theorem forget {G : Guard} (walk : Through G i A xs B) : Parameters A xs B := by
  induction walk with
  | stop => exact .start
  | enter _ _ ih => exact .apply ih

theorem rest {G : Guard} (walk : Through G i A (xs ++ ys) B)
    (base : Parameters A xs C) : Parameters C ys B := by
  obtain ⟨_,head,tail⟩ := Spec.ProjectionWalk.split.mp walk
  obtain rfl := base.unique (forget head)
  exact forget tail

omit [Structural D] in
theorem append {f : Expr} (head : D.term env b f)
    (args : List.Forall₂ (D.term env) words xs) :
    D.term env (FieldSpine.spine b words) (f.appN xs) := by
  induction args generalizing b f with
  | nil => exact head
  | cons val _ ih => exact ih (D.app head val)

theorem fieldsAt (active : P owner) (obj : D.term env a x) (js : List Nat) :
    List.Forall₂ (D.term env)
      (js.map (fun k => project (env.recordAt owner).1 (env.recordAt owner).2 (position k) a))
      (js.map (fun k => Expr.proj owner k x)) := by
  induction js with
  | nil => exact .nil
  | cons j _ ih => exact .cons (Structural.projectWord (D := D) active obj j) ih

/-- Follow the authored reconstruction directly. Expressions with the
same reading can have different spellings. Only the end rule requires
literal equality with the receiver type. -/
theorem telescope (active : P owner) (obj : D.term env a x) (locals : Locals hs)
    (separate : Separates U P P env env) (ty : D.term env w (typeOf owner ls ps))
    (base : D.term env b y) (input : D.term env v C)
    (ends : Parameters C (fields owner x j i) (typeOf owner ls ps))
    (actual : From (Issued old)
      ⟨Ω,hs,rebuilt w (env.recordAt owner).1 (env.recordAt owner).2 a (position j) v b z⟩) :
    D.term env z (y.appN (fields owner x j i)) := by
  have clean : ∀ k, Issued old k → Introductions.Clear (judgment% "rebuilt") k := by
    rintro _ ⟨_,_,rfl⟩; nofun
  have quiet : ∀ k ∈ hs, Introductions.Clear (judgment% "rebuilt") k := by
    intro k h; cases locals _ h <;> nofun
  induction i generalizing j y b v C with
  | zero =>
    cases ends
    cases (RecordRebuild.steps.recover clean quiet rfl).mp actual with
    | fieldAt =>
      obtain ⟨_,_,eq,_⟩ := D.atProduct separate.left input
      exact (ReadbackWalk.final_head _ _ _ eq).elim
    | done => exact base
  | succ i ih =>
    simp only [fields,List.range'_succ,List.map_cons] at ends ⊢
    cases ends with
    | apply tail =>
      cases (RecordRebuild.steps.recover clean quiet rfl).mp actual with
      | done => exact (ReadbackWalk.final_head _ _ _ (D.unique ty input separate)).elim
      | fieldAt _ _ _ _ _ _ _ _ _ rest =>
        obtain ⟨_,_,eq,_,body⟩ := D.atProduct separate.left input
        cases eq
        have atField := Structural.projectWord (D := D) active obj j
        exact ih (j := j+1) (D.app base atField) (D.plug body atField) tail rest

theorem rebuild (active : P owner) (obj : D.term env a x) (locals : Locals hs)
    (separate : Separates U P P env env)
    (ty : D.term env w (typeOf owner ls ps)) (base : D.term env b (typeOf ctor ls ps))
    (input : D.term env v C) (ends : Parameters C (fields owner x 0 i) (typeOf owner ls ps))
    (actual : From (Issued old) ⟨Ω,hs,rebuilt w (env.recordAt owner).1 (env.recordAt owner).2 a first v b z⟩) :
    D.term env z (expansion owner ctor ls ps x i) := by
  have result := telescope active obj locals separate ty base input ends actual
  rw [expansion,Expr.appN_append,List.range_eq_range']
  exact result

end
end ReadbackApplications
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
