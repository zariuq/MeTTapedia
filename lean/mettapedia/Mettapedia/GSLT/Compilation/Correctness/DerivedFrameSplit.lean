module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOuter
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitRules
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A declared policy acting inside an editor's binder

Both stages read the complete SplitRequests module. The outer name is
abstracted outside the policy's existing binder. Under the two binders,
the editor therefore occupies position one and the local argument
occupies position zero. The display name is kept on the outer binder.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Editors

open Ordered
open Ordered.Split (earlier later first last)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)

theorem table (key : String) (allowed : List Pattern) (copies : ℕ)
    (fixed : ∀ σ : Equiv.Perm String, ∀ e ∈ allowed, renameFVars σ e = e) :
    FreeNames.ProviderSupport (Batch.declare key allowed copies) [] := by
  intro a b _ _ name xs ys member
  simp only [Batch.declare] at member ⊢
  split at member
  · rename_i guard
    have same : xs.map (renameFVars (Equiv.swap a b)) = xs := by
      obtain ⟨x,inList,rfl⟩ := List.mem_map.mp guard.2
      simp [fixed _ _ inList]
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp member
    rw [same,ite_eq_left guard]
    exact List.mem_replicate.mpr ⟨by assumption,rfl⟩
  · cases member

theorem support_first : FreeNames.ProviderSupport earlier.provider [] := by
  refine table "marked" [Batch.a,Batch.b] 1 ?_
  intro σ e m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> simp [Batch.a,Batch.b,renameFVars]

theorem support_last : FreeNames.ProviderSupport later.provider [] := by
  refine table "approved" [Batch.a,Batch.sealedA] 1 ?_
  intro σ e m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> simp [Batch.a,Batch.sealedA,renameFVars]

def sourceGuide := FreeNames.fromProvider earlier (compatible _) [] support_first
def targetGuide := FreeNames.fromProvider later (compatible _) [] support_last

def under (s : Stage.Guide A) : Port A :=
  ⟨s,"Box",[],[],.lambda (some "editor") (.bvar 0),["external"]⟩

def source : Context earlier := [.scope (under sourceGuide)]
def target : Context later := [.scope (under targetGuide)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem no_equations : Ordered.Split.entry.language.equations = [] := by
  apply Option.some.inj
  rw [← Option.map_some (f := fun d : AuthoredCompilation.Declaration => d.language.equations),
    ← Ordered.Split.installed_eq]
  kernel_reflexivity

set_option maxRecDepth 85000 in
set_option maxHeartbeats 2400000 in
theorem fresh : "external" ∉ targetGuide.literals := by
  change "external" ∉ [] ++ FreeNames.signature Ordered.Split.entry.language
  rw [FreeNames.signature,Ordered.Split.OpenJob.rules,no_equations]
  decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 2000000 in
theorem okay :
    accepts source Ordered.Split.original.event ∧ accepts target first.event ∧
    accepts target last.event := by
  have h : decide (∀ z ∈ ["external"], z ∉ targetGuide.literals) = true := by
    simpa using fresh
  have j : decide (∀ z ∈ ["external"], z ∉ sourceGuide.literals) = true := h
  simp only [source,target,accepts,Slot.accepts,Port.accepts,under,h,j]
  decide +kernel

def displayed (op : String) (tail : Pattern) :=
  Pattern.apply "Box" [.lambda (some "editor")
    (Batch.grouped "Box" (.apply op [.bvar 1,.bvar 0,tail]))]

set_option maxHeartbeats 2000000 in
theorem scope_test :
    wrap source Ordered.Split.original.start = displayed "Run" Batch.b ∧
    wrap target first.start = displayed "Start" Batch.sealedA ∧
    wrap target first.finish = displayed "Pending" Batch.sealedA ∧
    wrap target last.start = displayed "Pending" Batch.sealedA ∧
    wrap target last.finish = displayed "End" Batch.sealedA := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> kernel_reflexivity

end Editors

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
