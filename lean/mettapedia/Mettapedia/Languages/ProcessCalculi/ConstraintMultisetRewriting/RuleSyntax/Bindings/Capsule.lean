module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Recursive
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk

/-!
# A uniform receiver for nested programs

A lab stores a rule, its private knowledge and an input. An enclosure
stores a policy and a private world at a local address. Running a lab can
install a new rule, update the knowledge and introduce an enclosure. To
run an enclosure, the receiver needs permission and one step of the very
same receiver on its contents. Permission can be consumed.

There is one type of world, one site and a slot argument. The local
services describe application of a leaf rule and the permission algebra.
Neither has access to a private stepping oracle. A publication consumes
the occupied slot and produces the result at its successor.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Capsule

open Interface (Frames)
open Worlds.Packages (Term extend)
open Recursive (Model Call Service)
open Adaptive (ask done Returns returns_ask returns_done)
open LocalProgram (execute consistent Questions)

inductive Payload (C K D G : Type)
  | lab (rule : C) (knowledge : K) (input : D)
  | room (policy : G) (slot : ℕ) (child : Payload C K D G)
  deriving Repr, DecidableEq

abbrev World (C K D G : Type) := ℕ × Payload C K D G

structure Reply (C K D G : Type) where
  rule : C
  knowledge : K
  result : D
  wrap : Option G
  deriving Repr, DecidableEq

structure Program (C K D G : Type) where
  apply : C → K → D → List (Reply C K D G)
  permit : G → Option G

variable {C K D G : Type} (L : Program C K D G)

def Reply.install (r : Reply C K D G) : Payload C K D G :=
  let v := Payload.lab r.rule r.knowledge r.result
  match r.wrap with
  | none => v
  | some g => .room g 0 v

/-- All immediate outcomes. The recursive call descends only into
already received syntax. A new room is installed for a subsequent firing. -/
def run : Payload C K D G → List (Payload C K D G)
  | .lab c k d => (L.apply c k d).map Reply.install
  | .room g i w =>
    match L.permit g with
    | none => []
    | some next => (run w).map fun u => .room next (i+1) u

def compute (w : World C K D G) : List (World C K D G) :=
  (run L w.2).map fun p => (w.1+1,p)

def reaction (r : Recursive.Relation (World C K D G)) :
    Payload C K D G → Payload C K D G → Prop
  | .lab c k d,p => ∃ out ∈ L.apply c k d, out.install = p
  | .room g i child,p => ∃ h j y, L.permit g = some h ∧ r (i,child) (j,y) ∧
      Payload.room h j y = p

def advance (r : Recursive.Relation (World C K D G)) (x y : World C K D G) :=
  y.1 = x.1 + 1 ∧ reaction L r x.2 y.2

inductive Op (T C K D G : Type) : Type → Type → Type 1
  | receive : Op T C K D G (Option (T ⊕ Payload C K D G)) (Payload C K D G)
  | invoke : Op T C K D G (C × K × D) (Reply C K D G)
  | gate : Op T C K D G G G

def meaning {T : Type} : Meaning (Op T C K D G) := fun op =>
  match op with
  | .receive => fun x p => x = some (.inr p)
  | .invoke => fun x r => r ∈ L.apply x.1 x.2.1 x.2.2
  | .gate => fun g h => L.permit g = some h

universe uO
variable {Obj : Type uO} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
    (X : Frames Tm Hom) (a : Obj)

abbrev Data (Tm : Obj → Type) (C K D G : Type) := Term Tm (Payload C K D G)
abbrev Base (Tm : Obj → Type) (C K D G : Type) (b : Obj) := Op (Tm b) C K D G
abbrev Ops (Tm : Obj → Type) (C K D G : Type) :=
  Questions (Data Tm C K D G) ℕ ℕ (Service (World C K D G) (Base Tm C K D G))

def expose (w : World C K D G) : Snapshot (Data Tm C K D G) ℕ ℕ :=
  ⟨a,[],{w.1},fun _ => .inr w.2⟩

abbrev Edit (Tm : Obj → Type) (Hom : Obj → Obj → Type) (C K D G : Type) (a : Obj) :=
  Change (Data Tm C K D G) Hom ℕ ℕ a

def transfer (i : ℕ) (p : Payload C K D G) : Edit Tm Hom C K D G a :=
  ⟨a,X.id a,⟨[i],[],[i+1]⟩,[],[.inr p],[]⟩

def process (p : Payload C K D G) :
    Adaptive.Program (Ops Tm C K D G a) (Payload C K D G) :=
  match p with
  | .lab c k d => ask (.call (.base .invoke)) (c,k,d) fun out => done out.install
  | .room g i child =>
    ask (.call (.base .gate)) g fun h =>
    ask (.call .inside) (i,child) fun w => done (.room h w.1 w.2)

def receiver (i : ℕ) :
    Adaptive.Program (Ops Tm C K D G a) (Edit Tm Hom C K D G a) :=
  ask .slot i fun x =>
  ask (.call (.base .receive)) x fun p =>
  Adaptive.thenDo (process a p) fun result => done (transfer X a i result)

def model : Model (World C K D G) (Base Tm C K D G) (Data Tm C K D G) Hom ℕ ℕ where
  expose := expose a
  Site _ := Unit
  Input _ := ℕ
  localService _ := meaning L
  code b _ i := receiver X b i
  prior _ _ := 1

variable (r : Recursive.Relation (World C K D G)) (x y : World C K D G)

abbrev read : Meaning (Ops Tm C K D G a) :=
  Access.meaning (Recursive.serve (model L X a) r a)
    (Access.atCut (expose (Tm := Tm) a x))

theorem process_iff (p z : Payload C K D G) :
    Returns (read L X a r x) (process a p) z ↔ reaction L r p z := by
  cases p with
  | lab c k d =>
    rw [process,returns_ask]
    exact exists_congr fun _ => and_congr_right (fun _ => returns_done ..)
  | room g i child =>
    rw [process,returns_ask,reaction]
    constructor
    · rintro ⟨h,grant,tail⟩
      obtain ⟨⟨j,u⟩,step,last⟩ := (returns_ask ..).mp tail
      exact ⟨h,j,u,grant,step,(returns_done ..).mp last⟩
    · rintro ⟨h,j,u,grant,step,rfl⟩
      exact ⟨h,grant,(returns_ask ..).mpr ⟨(j,u),step,(returns_done ..).mpr rfl⟩⟩

theorem receiver_iff (i : ℕ) (edit : Edit Tm Hom C K D G a) :
    Returns (read L X a r x) (receiver X a i) edit ↔
      i = x.1 ∧ ∃ p, reaction L r x.2 p ∧ transfer X a i p = edit := by
  simp only [receiver,returns_ask,Adaptive.returns_then,returns_done,process_iff]
  constructor
  · rintro ⟨v,h,p,eq,z,ok,last⟩
    change (Access.atCut (expose (Tm := Tm) a x)).slot i = v at h
    change v = some (.inr p) at eq
    rw [eq] at h
    simp [Access.atCut,expose] at h
    obtain ⟨here,same⟩ := h
    exact ⟨here,z,same.symm ▸ ok,last⟩
  · rintro ⟨rfl,z,ok,last⟩
    refine ⟨some (.inr x.2),?_,x.2,rfl,z,ok,last⟩
    change (Access.atCut (expose (Tm := Tm) a x)).slot x.1 = some (.inr x.2)
    simp [Access.atCut,expose]


theorem enabled (p : Payload C K D G) :
    (transfer X a x.1 p).Legal (expose a x) ∧
      consistent (extend X _) a ((transfer X a x.1 p).facts (extend X _) (expose a x)) := by
  constructor
  · refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,(fun _ h => nomatch h)⟩ <;>
      simp [transfer,Change.commit,Selection.commit,expose]
  · exact ⟨a,X.id a,fun _ h => nomatch h⟩

theorem same_iff (p : Payload C K D G) :
    Locality.Same (publish (extend X _) (expose a x) (transfer X a x.1 p)) (expose a y) ↔
      y = (x.1+1,p) := by
  have live : (publish (extend X _) (expose a x) (transfer X a x.1 p)).present = {x.1+1} := by
    simp [publish,transfer,Selection.commit,expose,MeTTaCalculus.OccurrenceCommits.fire]
  constructor
  · rintro ⟨lab,agrees,equal⟩
    rw [live] at agrees
    have same := agrees (x.1+1) (Finset.mem_singleton_self _)
    have eq : (publish (extend X _) (expose a x) (transfer X a x.1 p)).label (x.1+1) = .inr p := by
      simp [publish,transfer,relabel]
    rw [eq] at same
    have addr : x.1+1 = y.1 := by
      have h := congrArg Snapshot.present equal
      change (publish (extend X _) (expose a x) (transfer X a x.1 p)).present = {y.1} at h
      rw [live,Finset.singleton_inj] at h
      exact h
    have data : lab = (fun _ => .inr y.2) := by
      have h := (Snapshot.mk.inj equal).2.2.2
      exact eq_of_heq h
    rw [data] at same
    exact Prod.ext addr.symm (Sum.inr.inj same)
  · rintro rfl
    refine ⟨(fun _ => .inr p),?_,?_⟩
    · intro i hi
      rw [live,Finset.mem_singleton] at hi
      subst i
      simp [publish,transfer,relabel]
    · simp [publish,transfer,Change.facts,Selection.commit,expose,
        MeTTaCalculus.OccurrenceCommits.fire]

theorem layer_iff :
    Recursive.layer (model L X a) (extend X _) (consistent (extend X _)) r x y ↔
      advance L r x y := by
  constructor
  · rintro ⟨u,h,same⟩
    obtain ⟨⟨⟩,i,log,edit,ok,_,_,rfl⟩ := (LocalProgram.produces ..).mp h
    obtain ⟨rfl,p,step,rfl⟩ := (receiver_iff L X a r x i edit).mp ⟨log,ok⟩
    obtain rfl := (same_iff X a x y p).mp same
    exact ⟨rfl,step⟩
  · rintro ⟨slot,ok⟩
    obtain ⟨log,run⟩ := (receiver_iff L X a r x x.1 (transfer X a x.1 y.2)).mpr
      ⟨rfl,y.2,ok,rfl⟩
    obtain ⟨valid,law⟩ := enabled X a x y.2
    exact ⟨_,(LocalProgram.produces ..).mpr ⟨(),x.1,log,_,run,valid,law,rfl⟩,
      (same_iff X a x y y.2).mpr (Prod.ext slot rfl)⟩

abbrev Step := Recursive.Step (model L X a) (extend X _) (consistent (extend X _))

theorem unfolds : Step L X a x y ↔ advance L (Step L X a) x y :=
  (Recursive.unfold ..).trans (layer_iff ..)

theorem compute_iff : y ∈ compute L x ↔ advance L (fun x y => y ∈ compute L x) x y := by
  rcases x with ⟨i,p⟩
  rcases y with ⟨j,q⟩
  cases p with
  | lab c k d =>
    simp [compute,run,advance,reaction,Prod.mk.injEq]
    grind
  | room g k child =>
    cases grant : L.permit g with
    | none => simp [compute,run,advance,reaction,grant]
    | some next =>
      simp [compute,run,advance,reaction,grant,Prod.mk.injEq]
      grind

/-- Smaller private inputs force uniqueness of every fixed point.
The output may be deeper than the input. -/
theorem unique (fixed : ∀ x y, r x y ↔ advance L r x y) :
    ∀ x y, r x y ↔ y ∈ compute L x := by
  rintro ⟨i,p⟩ y
  induction p generalizing i y with
  | lab c k d =>
    rw [fixed,compute_iff]
    rfl
  | room g j child ih =>
    rw [fixed,compute_iff]
    simp only [advance,reaction,ih]

theorem correct : Step L X a x y ↔ y ∈ compute L x :=
  unique L _ (unfolds L X a) x y


def depth : Payload C K D G → ℕ
  | .lab _ _ _ => 1
  | .room _ _ child => depth child + 1

abbrev approximation := Recursive.stage (model L X a) (extend X _) (consistent (extend X _))

/-- The budget is for nested calls. It does not bound latency of a
service or the number of alternative leaf replies. -/
theorem stage_iff (n : ℕ) :
    approximation L X a n x y ↔ depth x.2 ≤ n ∧ Step L X a x y := by
  induction n generalizing x y with
  | zero =>
    have pos : 0 < depth x.2 := by cases x.2 <;> simp [depth]
    exact ⟨fun h => False.elim h,fun h => (Nat.not_le.mpr pos h.1).elim⟩
  | succ n ih =>
    rw [unfolds]
    change Recursive.layer _ _ _ (approximation L X a n) x y ↔ _
    rw [layer_iff]
    rcases x with ⟨i,p⟩
    cases p with
    | lab c k d => simp [depth,advance,reaction]
    | room g j child =>
      simp only [depth,Nat.succ_le_succ_iff,advance,reaction,ih]
      constructor
      · rintro ⟨slot,h,addr,inside,gate,⟨bound,ok⟩,eq⟩
        exact ⟨bound,slot,h,addr,inside,gate,ok,eq⟩
      · rintro ⟨bound,slot,h,addr,inside,gate,ok,eq⟩
        exact ⟨slot,h,addr,inside,gate,⟨bound,ok⟩,eq⟩

/-- An empty finite result list certifies actual refusal in this
structurally descending fragment. -/
theorem exhausted :
    compute L x = [] ↔ ¬ ∃ y, Step L X a x y := by
  constructor
  · rintro none ⟨z,h⟩
    have mem := (correct L X a x z).mp h
    rw [none] at mem
    exact List.not_mem_nil mem
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun z mem => no ⟨z,(correct L X a x z).mpr mem⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Capsule
