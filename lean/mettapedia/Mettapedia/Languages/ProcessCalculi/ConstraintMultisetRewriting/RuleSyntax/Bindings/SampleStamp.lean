module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.CollectionCut
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionStamp

/-!
# A persistent version for collected samples

One legal publication preserves a sample reading exactly when it neither
takes nor makes a sample. Across a path of publications this condition
on every step still suffices. Backtracking to the same visible contents
is possible, so a failed stamp test asks for fresh evidence.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleStamp
open Interface (Frames)
open Worlds.Packages (extend)
open MeTTaCalculus.OccurrenceCommits
open Collect RegionStamp CollectionCut

variable {Obj O V Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
    (X : Frames Tm Hom) (s t : Snapshot (Data Tm O V) O Q) [DecidableEq O]

def samples : Observer (extend X (Row O V)) V where
  read x := match x with
    | .inr (.sample v) => some v
    | _ => none
  natural := by
    rintro a b σ (x|r)
    · rfl
    · cases r <;> rfl

theorem mem (o : O) : o ∈ rows s ↔ (view (samples X) s o).isSome := by
  rw [rows,Finset.mem_filter]
  by_cases live : o ∈ s.present
  · cases h : s.label o with
    | inl => simp [isSample,samples,view,h,live]
    | inr r => cases r <;> simp [isSample,samples,view,h,live]
  · simp [view,live]

variable (p : Proposal (Hom := Hom) s)

/-- With fresh makes and single consumption a visible write cannot be
cancelled in the very same publication. -/
theorem one_edit (ok : p.Legal s) :
    quiet (samples X) s p = true ↔ rows (publish (extend X _) s p) = rows s := by
  constructor
  · intro h
    ext o
    rw [mem X, mem X, (RegionStamp.exact _ _ _ ok).mp h]
  · intro same
    have domains (o : O) :
        (view (samples X) (publish (extend X _) s p) o).isSome =
        (view (samples X) s o).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [← mem, ← mem, same]
    rw [quiet_iff]
    constructor
    · intro o taken
      obtain ⟨dead, seen⟩ := consumed (samples X) s p ok o taken
      have h := domains o
      rw [dead,seen] at h
      simpa using h.symm
    · intro x made
      rw [← List.map_snd_zip (l₁ := p.selection.made) ok.2.2.1.ge] at made
      obtain ⟨⟨o,y⟩,atSlot,rfl⟩ := List.mem_map.mp made
      obtain ⟨seen,dead⟩ := produced (samples X) s p ok atSlot
      have h := domains o
      rw [seen,dead] at h
      simpa using h

variable [AddCommMonoid V]

theorem projected (o : O) (ho : o ∈ rows s) :
    view (samples X) s o = some (value s o) := by
  obtain ⟨live,yes⟩ := Finset.mem_filter.mp ho
  cases h : s.label o with
  | inl => simp [isSample,h] at yes
  | inr r => cases r <;> simp_all [view, value, samples, isSample]

theorem reading (same : view (samples X) t = view (samples X) s) :
    observe t = observe s := by
  have membership : rows t = rows s := by
    ext o
    rw [mem X,mem X,same]
  apply sufficient s t membership
  intro o ho
  have h := congrFun same o
  rw [projected X t o ho, projected X s o (membership ▸ ho)] at h
  exact Option.some.inj h

theorem quiet_iff_reading (ok : p.Legal s) :
    quiet (samples X) s p = true ↔ observe (publish (extend X _) s p) = observe s := by
  constructor
  · intro h
    exact reading X s _ ((RegionStamp.exact _ _ _ ok).mp h)
  · intro h
    exact (one_edit X s p ok).mpr (congrArg Reading.ids h)

/-- The checker uses only the saved aggregate, equality of a counter,
and the current request and destination. The bound on maintaining the
counter is `RegionStamp.meter_spec`. -/
theorem across [LinearOrder V] (changes : Edits (extend X _) s t) (n : ℕ)
    (same : changes.version (samples X) n = n)
    (i j : O) (q : Q) (minimum : V) (w : Q) (external : V → V → Prop)
    (out : Proposal (Hom := Hom) t) :
    finish t X i j q minimum (observe s) = some out ↔
      accepted t X i j q minimum w external out :=
  fresh t X i j q minimum w external _
    (reading X s t (changes.retained (samples X) n same)) out

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleStamp
