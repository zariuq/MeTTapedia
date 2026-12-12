module

public import Mettapedia.GSLT.Control.LocalStrategyCycles

/-! # Progress through subsidiary calls and restored frames

A field can resume on any admissible return. A root has exactly one
candidate with an admissible reduct. These local conditions imply that
a loaded call either returns or continues along a forced infinite path.
The argument does not require equality of stacks or a repeated state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Progress
open Mettapedia.Machines.Refocusing
variable {T M F E : Type} {l : Language T M F E} {allowed : M → Prop} {domain : T → Prop}

inductive Ready (l : Language T M F E) (allowed : M → Prop) (domain : T → Prop) :
    M → T → Offer T M F E → Prop where
  | value {m t} (ok : domain t) : Ready l allowed domain m t .value
  | root {m t e} (ok : domain e.2) : Ready l allowed domain m t (.root e [])
  | child {m t sub x rest} (mode : allowed sub) (ok : domain x.child)
      (resume : ∀ v, domain v → Ready l allowed domain m (x.put v) (inspect l m (x.put v) rest)) :
      Ready l allowed domain m t (.child sub x rest)

def Total (l : Language T M F E) (allowed : M → Prop) (domain : T → Prop) :=
  ∀ m t, allowed m → domain t → Ready l allowed domain m t (inspect l m t (l.word m t))

private inductive StackOK (l : Language T M F E) (allowed : M → Prop) (domain : T → Prop) (root : M) :
    {m : M} → Stack T M F E root m → Prop where
  | nil : StackOK l allowed domain root .nil
  | cons {outer inner : M} {k : Stack T M F E root outer} {f : Frame T M F} (mode : allowed outer)
      (tail : StackOK l allowed domain root k)
      (resume : ∀ v, domain v → Ready l allowed domain outer (f.put v) (inspect l outer (f.put v) f.rest)) :
      StackOK l allowed domain root (m := inner) (k.cons f)

private inductive Valid (l : Language T M F E) (allowed : M → Prop) (domain : T → Prop) (root : M) :
    Config T M F E root → Prop where
  | eval {m t k} (mode : allowed m) (ok : domain t) (stack : StackOK l allowed domain root (m := m) k) :
      Valid l allowed domain root (.search (.eval t k))
  | ret {m t k} (ok : domain t) (stack : StackOK l allowed domain root (m := m) k) :
      Valid l allowed domain root (.search (.ret t k))
  | focus {m t k e} (mode : allowed m) (ok : domain e.2) (stack : StackOK l allowed domain root (m := m) k) :
      Valid l allowed domain root (.focus k (t,e,[]))
  | attempt {m t k e} (mode : allowed m) (ok : domain e.2) (stack : StackOK l allowed domain root (m := m) k) :
      Valid l allowed domain root (.attempt k (t,e,[]) e)

private theorem dispatch {root m t o} (ready : Ready l allowed domain m t o) (active : allowed m)
    {k : Stack T M F E root m} (stack : StackOK l allowed domain root k) :
    Valid l allowed domain root (Configuration.dispatch k (o.decision m t)) := by
  cases ready with
  | value ok => exact .ret ok stack
  | root ok => exact .focus active ok stack
  | child mode ok resume => exact .eval mode ok (.cons active stack resume)

private theorem advance (total : Total l allowed domain) {root q} (valid : Valid l allowed domain root q) :
    (∃ v, q = .search (.ret v .nil)) ∨
      ∃ r, ((machine l).machine root).step q = [r] ∧ Valid l allowed domain root r := by
  cases valid with
  | eval mode ok stack => exact Or.inr ⟨_,rfl,dispatch (total _ _ mode ok) mode stack⟩
  | ret ok stack =>
    cases stack with
    | nil => exact Or.inl ⟨_,rfl⟩
    | cons mode rest resume => exact Or.inr ⟨_,rfl,dispatch (resume _ ok) mode rest⟩
  | focus mode ok stack => exact Or.inr ⟨_,rfl,.attempt mode ok stack⟩
  | attempt mode ok stack => exact Or.inr ⟨_,rfl,.eval mode ok stack⟩

/-- On the declared domain, absence of any finite returning path is exactly
the existence of an infinite run taking the sole successor at every step. -/
theorem infinite_iff (total : Total l allowed domain) {m t} (mode : allowed m) (input : domain t) :
    (∃ stream : Nat → Config T M F E m, stream 0 = .search (.eval t .nil) ∧
      ∀ n, ((machine l).machine m).step (stream n) = [stream (n+1)]) ↔
      ∀ w v, ¬Path l (.search (.eval (kind := m) t .nil)) w (.search (.ret v .nil)) := by
  constructor
  · rintro ⟨stream,start,edges⟩ w v path
    have past {q : Config T M F E m} {z} (steps : Path l q z (.search (.ret v .nil))) :
        ∀ n, q ≠ stream n := by
      generalize ending : Configuration.search (.ret v (.nil : Stack T M F E m m)) = target at steps
      induction steps with
      | nil =>
        rintro n eq
        have edge := edges n
        rw [←eq,←ending] at edge
        contradiction
      | cons edge _ ih =>
        rintro n eq
        have next := edges n
        rw [←eq] at next
        exact ih ending (n+1) (List.mem_singleton.mp (next ▸ edge))
    exact past path 0 start.symm
  · intro no
    let start : Config T M F E m := .search (.eval t .nil)
    let next := ((machine l).machine m).step
    let stream (n : Nat) : Config T M F E m := Nat.rec (motive := fun _ => Config T M F E m) start (fun _ q => (next q).headD q) n
    have reach (n : Nat) : Valid l allowed domain m (stream n) ∧ ∃ w, Path l start w (stream n) := by
      induction n with
      | zero => exact ⟨.eval mode input .nil,[],.nil⟩
      | succ n ih =>
        obtain ⟨ok,w,path⟩ := ih
        obtain ⟨v,end_⟩ | ⟨r,only,good⟩ := advance total ok
        · exact False.elim (no _ v (end_ ▸ path))
        · have step : stream (n+1) = r := by change (next (stream n)).headD _ = _; rw [show next (stream n) = [r] from only]; rfl
          rw [step]
          exact ⟨good,_,path.append (.cons (only ▸ List.mem_cons_self) .nil)⟩
    refine ⟨stream,rfl,fun n => ?_⟩
    obtain ⟨ok,w,path⟩ := reach n
    obtain ⟨v,end_⟩ | ⟨r,only,_⟩ := advance total ok
    · exact False.elim (no _ v (end_ ▸ path))
    · change next (stream n) = [(next (stream n)).headD _]
      rw [show next (stream n) = [r] from only]; rfl

end Mettapedia.GSLT.Control.LocalStrategy.Progress
