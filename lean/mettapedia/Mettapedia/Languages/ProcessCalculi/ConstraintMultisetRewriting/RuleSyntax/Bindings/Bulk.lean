module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Access

/-!
# Asking for a whole finite world using its actual live addresses

Bulk reads below are derived programs. A client supplies a presentation
of each finite set of addresses. The result is independent of that order.
The transcript retains the order, asks for every live payload, and never
queries the payload of an erased slot.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Adaptive

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe uOp uA uB
variable {Op : Type → Type → Type uOp} {A : Type uA} {B : Type uB}
  (I : Meaning Op)

def Returns (p : Program Op A) (a : A) := ∃ log, Authorized (admits I) p log a

def done (a : A) : Program Op A := Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure a

def thenDo (p : Program Op A) (f : A → Program Op B) : Program Op B :=
  Mettapedia.GSLT.Dynamics.ResumptionAlgebra.bind p f

@[simp] theorem returns_done (x y : A) : Returns I (done x) y ↔ x = y := by
  simp [Returns,Authorized,done,records_pure,Available]

@[simp] theorem returns_ask {A B : Type} {C : Type uA} (op : Op A B) (a : A) (k : B → Program Op C) (z : C) :
    Returns I (ask op a k) z ↔ ∃ b, I op a b ∧ Returns I (k b) z := by
  constructor
  · rintro ⟨xs,h⟩
    obtain ⟨b,us,g,_,last⟩ := (asks ..).mp h
    exact ⟨b,g,us,last⟩
  · rintro ⟨b,g,us,last⟩
    exact ⟨_,(asks ..).mpr ⟨b,us,g,rfl,last⟩⟩

@[simp] theorem returns_then (p : Program Op A) (k : A → Program Op B) (z : B) :
    Returns I (thenDo p k) z ↔ ∃ a, Returns I p a ∧ Returns I (k a) z := by
  constructor
  · rintro ⟨xs,h⟩
    obtain ⟨a,us,vs,g,j,_⟩ := (authorized_bind (admits I) p k xs z).mp h
    exact ⟨a,⟨us,g⟩,vs,j⟩
  · rintro ⟨a,⟨us,g⟩,vs,j⟩
    exact ⟨_,(authorized_bind ..).mpr ⟨a,us,vs,g,j,rfl⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Adaptive

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk

open Adaptive (Returns ask done thenDo returns_ask returns_then returns_done)

structure Listing (O : Type) [DecidableEq O] where
  elements : Finset O → List O
  faithful : ∀ s, (elements s).toFinset = s
  once : ∀ s, (elements s).Nodup

universe uOp uObj
variable {T O Q : Type} {Local : Type → Type → Type uOp} [DecidableEq O]

/-- A listing always exists. Executable uses choose a concrete order. -/
noncomputable def arbitraryOrder : Listing O where
  elements := Finset.toList
  faithful _ := Finset.toList_toFinset _
  once _ := Finset.nodup_toList _

def sorted [LinearOrder O] : Listing O where
  elements s := s.sort (· ≤ ·)
  faithful s := by ext i; simp
  once s := s.sort_nodup _

structure Board (T O Q : Type) where
  facts : Access.Store T Q
  present : Finset O
  slot : O → Option T

abbrev Query (T O Q : Type) (Local : Type → Type → Type uOp) :=
  Adaptive.Program (Access.Op T O Q Local)

def gather : List O → Query T O Q Local (O → Option T)
  | [] => done (fun _ => none)
  | i :: rest => ask .slot i fun v =>
      thenDo (gather rest) fun next =>
      done (fun o => if o = i then v else next o)

variable (service : Meaning Local) (view : Access.Readout T O Q)

theorem gather_iff (is : List O) (f : O → Option T) :
    Returns (Access.meaning service view) (gather is) f ↔
      (fun i => if i ∈ is then view.slot i else none) = f := by
  induction is generalizing f with
  | nil => simp [gather]
  | cons i rest ih =>
    simp only [gather, returns_ask, Access.meaning, returns_then, returns_done, ih,
      exists_eq_left']
    have eq : (fun o => if o = i then view.slot i else if o ∈ rest then view.slot o else none) =
        fun o => if o ∈ i :: rest then view.slot o else none := by
      funext o
      by_cases h : o = i <;> simp [h]
    rw [eq]

def whole (order : Listing O) : Query T O Q Local (Board T O Q) :=
  ask .knowledge PUnit.unit fun k =>
    ask .region (fun _ => true) fun rows =>
      thenDo (gather (order.elements rows)) fun labels => done ⟨k,rows,labels⟩

variable {Obj : Type uObj} {Tm : Obj → Type} (s : Snapshot Tm O Q)

def visible : Board (Tm s.frame) O Q where
  facts := s.facts
  present := s.present
  slot := (Access.atCut s).slot

theorem whole_iff (order : Listing O) (out : Board (Tm s.frame) O Q) :
    Returns (Access.meaning service (Access.atCut s)) (whole order) out ↔ visible s = out := by
  have domain : (Access.atCut s).region (fun _ => true) = s.present := by
    ext i
    simp [Access.atCut]
  have point : (fun i => if i ∈ order.elements s.present then (Access.atCut s).slot i else none) =
      (Access.atCut s).slot := by
    funext o
    have mem : o ∈ order.elements s.present ↔ o ∈ s.present := by
      rw [← List.mem_toFinset,order.faithful]
    by_cases h : o ∈ s.present <;> simp [mem,h,Access.atCut]
  simp only [whole,returns_ask,Access.meaning,domain,returns_then,gather_iff,
    returns_done,exists_eq_left',point]
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Bulk
