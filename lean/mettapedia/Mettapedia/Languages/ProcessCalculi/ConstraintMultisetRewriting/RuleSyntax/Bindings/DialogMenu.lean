module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.DialogExecution

/-!
# A finite reply menu for a live task

Two slot lookups and one handler call suffice at a supplied pair of
addresses. The cost of the handler, each continuation application,
choice of addresses and publication are separate. A returned list
retains order and duplicates, even if none of its values has decidable
equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (Returns thenDo done)
open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (System consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
open Relation (ReflTransGen)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Q A E J O G : Type} {R : Q → Type}


abbrev Menu (J : Type) (R : Q → Type) (E : Type) :=
  J → (q : Q) → E → List (R q × E)

variable {T : Type} (offer : Menu J R E)

def supplies : Handler J R E := fun j q e a f => (a,f) ∈ offer j q e

structure Page (V : Type) where
  rows : List V
  lookups : Nat
  calls : Nat
  applications : Nat

def resumeAll {q : Q} (k : R q → Computation Q R A) (j : J) (xs : Transcript R) :
    List (R q × E) → List (Task J R A × E) × Nat
  | [] => ([],0)
  | (r,f)::rs =>
    let tail := resumeAll k j xs rs
    ((⟨j,k r,⟨q,r⟩ :: xs⟩,f) :: tail.1,tail.2+1)

theorem ordered {q : Q} (k : R q → Computation Q R A) (j : J)
    (xs : Transcript R) (rs : List (R q × E)) :
    resumeAll k j xs rs =
      (rs.map (fun v => (⟨j,k v.1,⟨q,v.1⟩ :: xs⟩,v.2)),rs.length) := by
  induction rs with
  | nil => rfl
  | cons v rs h => simp [resumeAll,h]

variable (read : O → Option (T ⊕ Cell J R A E))

def page (i : Sites O) : Page (Task J R A × E) :=
  match read i.job with
  | some (.inr (.inl ⟨j,WType.mk (Sum.inr q) k,xs⟩)) =>
    match read i.host with
    | some (.inr (.inr e)) =>
      let pairs := resumeAll k j xs (offer j q e)
      ⟨pairs.1,2,1,pairs.2⟩
    | _ => ⟨[],2,0,0⟩
  | _ => ⟨[],1,0,0⟩

theorem work (i : Sites O) :
    let p := page offer read i
    p.lookups ≤ 2 ∧ p.calls ≤ 1 ∧ p.applications = p.rows.length := by
  simp only [page]
  split
  · split
    · erw [ordered]
      simp
    · simp
  · simp

theorem member_iff (i : Sites O) (u : Task J R A) (f : E) :
    (u,f) ∈ (page offer read i).rows ↔
      ∃ t e, read i.job = some (.inr (.inl t)) ∧ read i.host = some (.inr (.inr e)) ∧
        Respond (supplies offer) t e u f := by
  constructor
  · simp only [page]
    split
    · rename_i j q k xs found
      split
      · rename_i e host
        erw [ordered]
        intro mem
        obtain ⟨⟨r,z⟩,ok,eq⟩ := List.mem_map.mp mem
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨_,_,found,host,.reply r ok⟩
      · simp
    · simp
  · rintro ⟨t,e,job,host,ok⟩
    cases ok with
    | @reply j q k xs _ _ r reply =>
      rw [page,job]
      simp only [perform,host,ordered]
      exact List.mem_map.mpr ⟨(r,f),reply,rfl⟩

variable (X : Frames Tm Hom) (prior : G) [DecidableEq O] (s : World Tm O G J R A E)

/-- Agreement includes the actual cells consumed and both published values. -/
theorem executes (t : World Tm O G J R A E) :
    (execution X (supplies offer) prior).Moves s t ↔ valid X s ∧
      ∃ i u f, (u,f) ∈ (page offer (Access.atCut s).slot i).rows ∧
        fresh s i ∧ next X s i u f = t := by
  rw [step_iff]
  simp only [member_iff,slot,received]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Dialog
