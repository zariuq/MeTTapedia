module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Compilation.EvaluationFrameReadback

/-! # The stored siblings and strategy stage suffice at every reachable return

A logical frame remembers its old focused argument. The emitted CEK frame
omits that argument and stores its siblings in source order. The stage in its
constructor identifies both the missing argument and the remaining demands.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (TermView)
open Control.StructuralValues
open EvaluationMachineLowering (Layout packFrame resumeFrame resume_erased)

abbrev DataFrame := Frame TermView.ofPattern

def FramePlaced (code : Code) (f : DataFrame) : Prop :=
  f.slot < f.args.length ∧ ∃ before, code.demand.order f.head = before ++ f.slot :: f.remaining

def JobPlaced (code : Code) : Job TermView.ofPattern → Prop
  | .eval _ => True
  | .fields c _ remaining => ∃ before, code.demand.order c = before ++ remaining

def Placed (code : Code) : State TermView.ofPattern → Prop
  | .run job k => JobPlaced code job ∧ ∀ f ∈ k, FramePlaced code f
  | .ret _ k => ∀ f ∈ k, FramePlaced code f

theorem placed_step {code : Code} {l env q w r} (edge : Step (code.strategy l env) q w r)
    (placed : Placed code q) : Placed code r := by
  cases edge with
  | enter => exact ⟨⟨[],rfl⟩,placed.2⟩
  | data => exact placed.2
  | rewrite => exact ⟨trivial,placed.2⟩
  | push atSlot =>
    obtain ⟨⟨before,order⟩,stack⟩ := placed
    refine ⟨trivial,fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | old
    · exact ⟨(List.getElem?_eq_some_iff.mp atSlot).choose,before,order⟩
    · exact stack f old
  | @pop v f k =>
    obtain ⟨_,before,order⟩ := placed f List.mem_cons_self
    exact ⟨⟨before ++ [f.slot],by simpa using order⟩,fun x h => placed x (List.mem_cons_of_mem _ h)⟩

theorem reachable_placed {code : Code} {l env t w q} (path : Runs (code.strategy l env) (.run (.eval t) []) w q) :
    Placed code q := by
  have move {a z b} (r : Runs (code.strategy l env) a z b) (p : Placed code a) : Placed code b := by
    induction r with
    | nil => exact p
    | cons h _ ih => exact ih (placed_step h p)
  exact move path ⟨trivial,by simp⟩

structure FrameView where
  head : String
  stage : Nat
  siblings : List Pattern

def storedFrame (code : Code) (f : DataFrame) : FrameView :=
  ⟨f.head,(code.demand.order f.head).length - (f.remaining.length + 1),f.args.eraseIdx f.slot⟩

def FrameView.resume (view : FrameView) (n : Layout) (code : Code) (v outer : Pattern) :
    Option (Job TermView.ofPattern × Pattern) := do
  let (term,k) ← resumeFrame n code.demand view.head view.stage (packFrame n view.head view.stage view.siblings outer) v
  let .apply head args := term | none
  return (.fields head args ((code.demand.order head).drop (view.stage + 1)),k)

theorem read_frame {code : Code} {f : DataFrame} (placed : FramePlaced code f) (n : Layout) (v outer : Pattern) :
    (storedFrame code f).resume n code v outer = some (f.resume v,outer) := by
  obtain ⟨inside,before,order⟩ := placed
  have stage : (code.demand.order f.head).length - (f.remaining.length + 1) = before.length := by simp [order]
  have atSlot : (code.demand.order f.head)[before.length]? = some f.slot := by simp [order]
  simp only [FrameView.resume,storedFrame,stage]
  rw [resume_erased n code.demand f.head before.length f.slot f.args outer v atSlot inside]
  simp [Frame.resume,order,List.drop_append]

private def SameResume (f g : DataFrame) := ∀ v, f.resume v = g.resume v

private theorem resumes {code : Code} {f g : DataFrame} (pf : FramePlaced code f) (pg : FramePlaced code g)
    (same : storedFrame code f = storedFrame code g) : SameResume f g := by
  intro v
  let n : Layout := {stem := "Cek"}
  have h := read_frame pf n v (.apply "" [])
  rw [same,read_frame pg] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

private theorem same_stack {code : Code} {k k' : List DataFrame}
    (valid : ∀ f ∈ k, FramePlaced code f) (valid' : ∀ f ∈ k', FramePlaced code f)
    (same : k.map (storedFrame code) = k'.map (storedFrame code)) : List.Forall₂ SameResume k k' := by
  induction k generalizing k' with
  | nil => cases k' <;> simp_all
  | cons f k ih =>
    cases k' with
    | nil => simp at same
    | cons g rest =>
      obtain ⟨h,hs⟩ := List.cons.inj same
      exact .cons (resumes (valid f List.mem_cons_self) (valid' g List.mem_cons_self) h)
        (ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) (fun x hx => valid' x (List.mem_cons_of_mem _ hx)) hs)

private theorem continue_same {s : Strategy TermView.ofPattern ReferenceStep.Witness} {k k' u w v}
    (h : Continues s k u w v) (same : List.Forall₂ SameResume k k') : Continues s k' u w v := by
  induction h generalizing k' with
  | nil => cases same; exact .nil
  | @cons k f u x a y v siblings _ ih =>
    cases same with
    | cons head tail => exact .cons (head u ▸ siblings) (ih tail)

/-- Erasing the old focused operand preserves and reflects every finite
guest-event word and final answer, through an arbitrary reachable stack. -/
theorem stored_stack_sufficient {code : Code} {l env k k' t t' x y u w v}
    (p : Runs (code.strategy l env) (.run (.eval t) []) x (.ret u k))
    (p' : Runs (code.strategy l env) (.run (.eval t') []) y (.ret u k'))
    (same : k.map (storedFrame code) = k'.map (storedFrame code)) :
    Runs (code.strategy l env) (.ret u k) w (.ret v []) ↔ Runs (code.strategy l env) (.ret u k') w (.ret v []) := by
  rw [← completes_iff,← completes_iff]
  exact ⟨fun h => continue_same h (same_stack (reachable_placed p) (reachable_placed p') same),
    fun h => continue_same h (same_stack (reachable_placed p') (reachable_placed p) same.symm)⟩

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
