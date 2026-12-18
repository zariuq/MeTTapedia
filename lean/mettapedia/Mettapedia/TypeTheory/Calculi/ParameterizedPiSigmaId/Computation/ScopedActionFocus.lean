module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionExecution

/-!
# An open continuation at the second component of a dependent pair

The first computation is finished. Nothing is waiting to commit.
Recover a code hole with its actual captured environments; evaluating
a replacement inherits exactly the preceding history. No operation on
an arbitrary opaque continuation is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeedMachine PolarizedNeedMachine.Settlement

variable {H O E F U : Type} {n m v k : ℕ}

structure Focus (H O E F U : Type) (n v k m : ℕ) where
  world : NeedWorld H O E F U m
  work : Work
  first : Tm H m
  native : Sub H n m
  values : Fin v → RuntimeValue H O E m
  needs : Fin k → CellId

namespace Focus

abbrev Body (H O E : Type) (n v k : ℕ) := Computation H O E n v k

def plug (z : Focus H O E F U n v k m) (p : Body H O E n v k) :
    NeedMachine H O E F U m :=
  ⟨z.world, .run (.evaluate ⟨n,v,k,p,z.native,z.values,z.needs⟩ (.pair z.first .done)) [], z.work⟩

abbrev Point (H O E F U : Type) (n v k m : ℕ) :=
  Focus H O E F U n v k m × Body H O E n v k

def split (n v k : ℕ) (s : NeedMachine H O E F U m) : Option (Point H O E F U n v k m) :=
  match s.control with
  | .run (.evaluate ⟨i,j,l,p,σ,vs,cs⟩ (.pair x .done)) [] =>
      if h : i = n ∧ j = v ∧ l = k then
        some (h.1 ▸ h.2.1 ▸ h.2.2 ▸
          ((⟨s.world,s.work,x,σ,vs,cs⟩,p) : Point H O E F U i j l m))
      else none
  | _ => none

theorem split_plug (z : Focus H O E F U n v k m) (p : Body H O E n v k) :
    split n v k (z.plug p) = some (z,p) := by
  simp [split,plug]

theorem plug_split {s : NeedMachine H O E F U m}
    {z : Focus H O E F U n v k m} {p : Body H O E n v k}
    (found : split n v k s = some (z,p)) : z.plug p = s := by
  obtain ⟨w,c,cost⟩ := s
  unfold split at found
  dsimp only at found
  split at found
  · split at found
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      cases found
      rfl
    · contradiction
  · contradiction

def edit (change : Focus H O E F U n v k m → Body H O E n v k → Body H O E n v k)
    (s : NeedMachine H O E F U m) : Option (NeedMachine H O E F U m) := do
  let (z,p) ← split n v k s
  pure (z.plug (change z p))

variable (f g : Focus H O E F U n v k m → Body H O E n v k → Body H O E n v k)
    {s : NeedMachine H O E F U m}

theorem edit_plug (z : Focus H O E F U n v k m) (p : Body H O E n v k) :
    edit f (z.plug p) = some (z.plug (f z p)) := by
  rw [edit,split_plug]; rfl

theorem edit_edit :
    (edit f s).bind (edit g) = edit (fun z p => g z (f z p)) s := by
  cases h : split n v k s with
  | none => simp [edit,h]
  | some pt =>
    obtain ⟨z,p⟩ := pt
    rw [← plug_split h,edit_plug,Option.bind_some,edit_plug,edit_plug]

theorem retained {s' : NeedMachine H O E F U m} (ok : edit f s = some s') :
    s'.world = s.world ∧ s'.work = s.work ∧
    ∃ z : Focus H O E F U n v k m, ∃ p, s = z.plug p ∧ s' = z.plug (f z p) := by
  cases h : split n v k s with
  | none => simp [edit,h] at ok
  | some pt =>
    obtain ⟨z,p⟩ := pt
    rw [← plug_split h,edit_plug,Option.some.injEq] at ok
    rw [← plug_split h,← ok]
    exact ⟨rfl,rfl,z,p,rfl,rfl⟩

variable (z : Focus H O E F U n v k m)

def prepend (r : Reading H E m) : Reading H E m :=
  ⟨.pair z.first r.answer,history z.world ++ r.history⟩

open Mettapedia.GSLT.Distinction.FrontierOccurrences

theorem settles {api : API H O F U m} {p : Body H O E n v k} {r : Plan H E m}
    (run : Follows api ⟨n,v,k,p,z.native,z.values,z.needs⟩ r) (ok : SlotBound z.world) :
    (observe api E).Settles inspect [z.plug p] (r.readings.map (some ∘ z.prepend)) r.cost := by
  let next (x : Reading H E m) := [some (z.prepend x)]
  have applyRun := run inspect z.world ok (.pair z.first .done) [] next (fun _ => 0)
  have last : ∀ x ∈ r.readings, ∀ after, Private z.world after →
      history after = history z.world ++ x.history →
      Finishes api inspect after (.returned (result (.pair z.first x.answer)) []) (next x) 0 := by
    intro x _ u _ same
    apply quiet (w' := u) (k' := .halted (result (.pair z.first x.answer)))
    · intro before; exact ⟨before.bump 0 0 0 0,rfl⟩
    · intro; rfl
    · intro work
      have done := Ledger.Stage.Settles.done (p := observe api E) (see := inspect)
        (s := ⟨u,.halted (result (.pair z.first x.answer)),work⟩) rfl
      simpa only [inspect,haltedOutcome,result,same,next,prepend] using done
  have map : r.readings.flatMap next = r.readings.map (some ∘ z.prepend) := by
    induction r.readings with
    | nil => rfl
    | cons h t ih => rw [List.flatMap_cons, ih]; rfl
  simpa [map,plug] using applyRun last z.work

theorem compiled {api : O → Tm H m → Tm H m} (tag : O → Option E)
    (q : ScopedComputation.Code H O n) (ok : SlotBound z.world) :
    (observe (implementation api) E).Settles inspect [z.plug (compile tag q)]
      ((plan tag api z.native q).readings.map (some ∘ z.prepend)) (plan tag api z.native q).cost :=
  z.settles (realize_compile tag api q z.native z.values z.needs).evaluates ok

theorem wrong_arity (p : Body H O E n v k) {j : ℕ} (diff : n ≠ j) :
    split j v k (z.plug p) = none := by
  simp [split,plug,diff]

theorem not_started (p : Closure H O E m) :
    edit f (start p) = none := by
  simp [edit,split,start]

end Focus

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace
