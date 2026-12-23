module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentRuns

/-!
# Local coverage suffices for an entire history

In this region, every available choice remains available to a live
controller covering the entire declared domain, however many alternatives
there are. Covering all inputs reduces to offering a block for each
checked firing, including its scope and premise witnesses.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R : Policy f)

/-- A commitment is available for this proof of the event. -/
def enabled (e : Event) :=
  ∃ r : Row f, r.input.val = e ∧ R r

theorem run_iff (xs : List Event) :
    (∃ ys, Run R xs ys) ↔ ∀ e ∈ xs, enabled R e := by
  induction xs with
  | nil => exact ⟨fun _ e m => (List.not_mem_nil m).elim,fun _ => ⟨[],(nil ..).mpr rfl⟩⟩
  | cons e xs ih =>
    constructor
    · rintro ⟨ys,run⟩
      obtain ⟨r,input,ok,rest,next,_⟩ := (cons ..).mp run
      intro x m
      rcases List.mem_cons.mp m with rfl|later
      · exact ⟨r,input,ok⟩
      exact ih.mp ⟨rest,next⟩ x later
    · intro all
      obtain ⟨r,input,ok⟩ := all e List.mem_cons_self
      obtain ⟨rest,tail⟩ := ih.mpr (fun x mem => all x (List.mem_cons_of_mem _ mem))
      exact ⟨_,(cons ..).mpr ⟨r,input,ok,rest,tail,rfl⟩⟩

theorem domain (p : History A) :
    (∃ q, policy R p q) ↔ ∀ e ∈ word p.block.val, enabled R e := by
  rw [← run_iff]
  constructor
  · rintro ⟨q,_,_,run⟩
    exact ⟨_,run⟩
  · rintro ⟨ys,run⟩
    obtain ⟨b,rfl⟩ := read R p.block ys run
    exact ⟨⟨_,_,b⟩,rfl,rfl,run⟩

/-- Each next challenge has an admissible row from its own witness,
irrespective of earlier rows selected by the controller. -/
theorem closed : Online.Closed (policy R) (policy R) f where
  allowed _ _ := id
  forward p q yes e need := by
    obtain ⟨x,y,h,pre⟩ := need
    have mem : e.val ∈ word x.block.val := pre.subset (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨⟨i,b⟩,eq,possible⟩ := (domain R x).mp ⟨y,h⟩ _ mem
    have same : i = e := Subtype.ext eq
    subst i
    obtain ⟨rs,seg,valid⟩ := (words ..).mp yes
    have demand : Online.Demand (policy R) (source (Online.extend rs e b)) := by
      refine ⟨x,y,h,?_⟩
      have right := seg.2.2.1
      rw [← right] at pre
      simpa [Online.extend,source] using pre
    obtain ⟨s,t,joined⟩ := Online.connected _ (by simp [Online.extend]) demand
    refine ⟨b,s,t,(words ..).mpr ⟨_,joined,?_⟩,?_,?_⟩
    · intro r found
      rcases List.mem_append.mp found with before|last
      · exact valid r before
      obtain rfl := List.mem_singleton.mp last
      exact possible
    · rw [← seg.2.2.1]
      simpa [Online.extend,source] using joined.2.2.1.symm
    · rw [← seg.2.2.2]
      simpa [Online.extend,target] using joined.2.2.2.symm

theorem sustainable : Online.Sustainable (lift R) :=
  (Online.exact_past_future ..).mpr ⟨past R,closed R⟩

theorem service_iff :
    Online.Service (lift R) ↔ ∀ e : Firing A, ∃ b, R ⟨e,b⟩ := by
  constructor
  · intro h e
    obtain ⟨r,eq,ok⟩ := (domain R _).mp (h.total (Exchange.unit e))
      e.val List.mem_cons_self
    rcases r with ⟨i,b⟩
    have same : i = e := Subtype.ext eq
    subst i
    exact ⟨b,ok⟩
  · intro all
    refine ⟨sustainable R,fun p => (domain R p).mpr ?_⟩
    intro e mem
    let x : Firing A := ⟨e,(Live.reads p.block.val).2 e mem⟩
    obtain ⟨b,h⟩ := all x
    exact ⟨⟨x,b⟩,rfl,h⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
