module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.ApartTerms

/-!
# Dependent movement and inference rules

A direct consequence has a declaration instance, a scoped assumption,
a decidable structural fact, or a chain of equations. A chain refers
to previously established equations at complete typed points. It
creates no new generators. An instance checks the substitution into
the rule telescope, the goal and all the premises.

The structural facts are inequalities and absences. An inequality is
decided for settled terms. Other terms take part in it through the
settled terms that display them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open Hosting.Premises CallReturn
open _root_.Relation (EqvGen ReflTransGen)

variable (T : Theory)


abbrev Query := Sequent T.judgments

/-- The structural facts of a theory. Two settled terms are unequal if
they have different values. The order in a bag and the order and the
repetition in a set do not count, and neither does what a declared law
of the theory removes. -/
def separated {T : Theory} (q : Query T) : Bool := separatedBy (fun _ => Display.differ T) q

theorem nominal_absent_iff {T : Theory} (Γ : Context n) (hs : List (Call T.judgments n))
    (a : Term n) (sort x : String) (t : Endpoint n) :
    separated (T := T) ⟨n,Γ,hs,.absent ⟨a,.const (Lean.Name.mkSimple (nominalHead sort x))⟩ t⟩ ↔
      x ∉ words t.value := by
  simp [separated,separatedBy]

theorem same_name {T : Theory} {Γ : Context n} {hs : List (Call T.judgments n)} (a b : Term n)
    (s t x : String) :
    ¬separated (T := T) ⟨n,Γ,hs,.absent ⟨a,.const (Lean.Name.mkSimple (nominalHead s x))⟩
      ⟨b,.const (Lean.Name.mkSimple (nominalHead t x))⟩⟩ := by
  simp only [nominal_absent_iff,free_word,List.mem_singleton,not_true_eq_false,not_false_eq_true]

theorem separated_iff {T : Theory} (Γ : Context n) (hs : List (Call T.judgments n))
    (a x y : Term n) :
    separated (T := T) ⟨n,Γ,hs,.apart a x y⟩ ↔ Display.differ T x y := Iff.rfl

def Ready (D : Query T → Prop) (qs : Tasks T.judgments) :=
  Valid T.entry qs.checks ∧ ∀ q ∈ qs.children, D q

def InstanceAt (D : Query T → Prop) (q : Query T) : Prop :=
  ∃ (i : T.Index) (n : Nat) (Γ : Context n) (hs : List (Call T.judgments n))
    (σ : Assignment (T.atIndex i).size n),
    let f := applyAt (T.atIndex i) Γ hs σ
    q = f.result ∧ Tasks.Holds T.entry D f.obligations

inductive Direct (D : Query T → Prop) : Query T → Prop where
  | source {q} (use : InstanceAt T D q) : Direct D q
  | assumption {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n)) (x : Call T.judgments n)
      (member : x ∈ hs) (checked : Valid T.entry (Sequent.mk n Γ hs (.judgment x)).requirements) :
      Direct D ⟨_,Γ,hs,.judgment x⟩
  | structural (q : Query T) (different : separated q) (checked : Valid T.entry q.requirements) :
      Direct D q
  | conversion {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n)) (a x y : Term n)
      (checked : Valid T.entry (Sequent.mk n Γ hs (.equation a x y)).requirements)
      (equal : EqvGen (PathConversion.equation observe D)
        ⟨_,Γ,hs,⟨a,x⟩⟩ ⟨_,Γ,hs,⟨a,y⟩⟩) :
      Direct D ⟨_,Γ,hs,.equation a x y⟩

theorem step_at (D : Query T → Prop) {q : Query T} {x y}
    (arrow : observe q = .step x y) :
    Direct T D q ↔ InstanceAt T D q := by
  refine ⟨?_,.source⟩
  intro used
  cases used with
  | source instanceAt => exact instanceAt
  | structural q different _ =>
    rcases q with ⟨n,Γ,hs,g⟩
    cases g with
    | step => cases different
    | _ => cases arrow
  | _ => cases arrow

inductive Citation where
  | site (i : T.Index) {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (σ : Assignment (T.atIndex i).size n)
  | assumption {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (index : Fin hs.length)
  | structural (q : Query T)
  | conversion {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n)) (a x y : Term n)
      (chain : List (Query T × Bool))

def permitted : Citation T → Bool
  | .site i Γ hs σ => (applyAt (T.atIndex i) Γ hs σ).obligations.waiting.isEmpty
  | .assumption .. => true
  | .structural q => separated q
  | .conversion Γ hs a x y chain =>
    PathPremises.follows (PathConversion.directed observe)
      ⟨_,Γ,hs,⟨a,x⟩⟩ ⟨_,Γ,hs,⟨a,y⟩⟩ chain

def activate : Citation T → Firing T.judgments
  | .site i Γ hs σ => applyAt (T.atIndex i) Γ hs σ
  | .assumption Γ hs i =>
    let q : Query T := ⟨_,Γ,hs,.judgment (hs.get i)⟩
    Firing.mk q ⟨q.requirements,[],[]⟩
  | .structural q => Firing.mk q ⟨q.requirements,[],[]⟩
  | .conversion Γ hs a x y chain =>
    let q : Query T := ⟨_,Γ,hs,.equation a x y⟩
    Firing.mk q ⟨q.requirements,chain.map Prod.fst,[]⟩

theorem citation_iff (D : Query T → Prop) (q : Query T) :
    (∃ i, permitted T i ∧ q = (activate T i).result ∧
      Ready T D (activate T i).obligations) ↔ Direct T D q := by
  constructor
  · rintro ⟨i,legal,rfl,valid,children⟩
    cases i with
    | site i Γ hs σ => exact .source ⟨i,_,Γ,hs,σ,rfl,List.isEmpty_iff.mp legal,valid,children⟩
    | assumption Γ hs i => exact .assumption Γ hs _ (List.get_mem hs i) valid
    | structural q => exact .structural q legal valid
    | conversion Γ hs a x y chain =>
      refine .conversion Γ hs a x y valid ((PathConversion.conversion_iff ..).mp ⟨chain,legal,?_⟩)
      intro use mem
      exact children _ (List.mem_map_of_mem mem)
  · intro step
    cases step with
    | source use =>
      obtain ⟨i,n,Γ,hs,σ,rfl,ready,valid⟩ := use
      exact ⟨.site i Γ hs σ,List.isEmpty_iff.mpr ready,rfl,valid⟩
    | assumption Γ hs x mem valid =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨.assumption Γ hs i,rfl,rfl,valid,fun _ h => by cases h⟩
    | structural q legal valid =>
      exact ⟨.structural q,legal,rfl,valid,fun _ h => by cases h⟩
    | conversion Γ hs a x y valid equal =>
      obtain ⟨xs,linked,proofs⟩ := (PathConversion.conversion_iff ..).mpr equal
      refine ⟨.conversion Γ hs a x y xs,linked,rfl,valid,?_⟩
      exact List.forall_mem_map.mpr proofs

def body (f : Tasks T.judgments) (h : Receipts f.checks) : Body (Query T) Unit Packet :=
  .check ⟨f.checks,h⟩ (PathPremises.sequence f.children)

theorem performs (D : Query T → Prop) (f : Tasks T.judgments) :
    (∃ h, (withoutFresh (body T f h)).holdsIn (fun g => g.verify T.entry) (fun q _ => D q) ()) ↔
      Ready T D f := by
  simp only [body,withoutFresh,PathPremises.explicit,Body.holdsIn,PathPremises.sequence_iff,
    Packet.verify,exists_and_right,replay_iff,Ready]

def direct : Program (Query T) Unit Packet (Citation T) where
  entry q i b := permitted T i ∧ q = (activate T i).result ∧
    ∃ h, b = body T (activate T i).obligations h
  holds p := p.verify T.entry

theorem direct_iff (D : Query T → Prop) (q : Query T) :
    (direct T).consequence (fun q _ => D q) q () ↔ Direct T D q := by
  rw [← citation_iff]
  constructor
  · rintro ⟨i,_,⟨valid,rfl,h,rfl⟩,ok⟩
    exact ⟨i,valid,rfl,(performs T _ _).mp ⟨h,ok⟩⟩
  · rintro ⟨i,valid,rfl,ready⟩
    obtain ⟨p,seen⟩ := (performs T _ _).mpr ready
    exact ⟨i,_,⟨valid,rfl,p,rfl⟩,seen⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
