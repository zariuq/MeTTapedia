module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlinePruning

/-!
# Executing a winning policy

The construction returns an actual deterministic controller. Each
successful source script gets exactly one checked receiving script.
The returned script is allowed by the original table.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (f : State A → State B) (t : Table A B)

/-- Table order breaks ties among choices with full continuation.
It is never used to discard an input challenge. -/
def first (w : Table A B) : Next f :=
  fun rs e => (responses w f (source rs) (target rs) e).head?

theorem first_resolves {w : Table A B} (h : Closed (allows t) (allows w) f)
    (start : Ready (allows t) (allows w) f [] []) :
    Resolves (allows t) (atRows (f := f) (allows w)) (first f w) where
  sound rs _ e b hit := by
    have read := (responses_iff w f (source rs) (target rs) e b).mp (List.mem_of_mem_head? hit)
    exact Or.inr (by simpa [source,target,extend] using read)
  serves rs state e need := by
    obtain ⟨b,ok⟩ := h.ready start state e need
    have hit := (responses_iff w f (source rs) (target rs) e b).mpr ok
    unfold first
    cases eq : responses w f (source rs) (target rs) e with
    | nil => rw [eq] at hit; cases hit
    | cons hd tl => exact ⟨hd,rfl⟩

def translator : Controller A B f := machine (first f (survivors f t))

theorem selects (pass : decideTable f t = true) :
    Selects (allows t) (translator f t) :=
  (first_resolves f t (closed f t) ((ready_iff ..).mp pass)).selects
    (Or.inl rfl) (fun _ => (closed f t).safe)

def build : Option (Controller A B f) :=
  if ready t (survivors f t) f [] [] then some (translator f t) else none

theorem success (u : Controller A B f) (made : build f t = some u) :
    Selects (allows t) u := by
  unfold build at made
  split at made
  · rename_i h; cases made; exact selects f t h
  · contradiction

theorem refusal :
    build f t = none ↔ ¬ ∃ u : Controller A B f, Selects (allows t) u := by
  rw [← decision]
  unfold build decideTable
  split <;> simp_all

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev applied (u : Controller A B f) (p : History A) (q : History B) :=
  Live.translates X a prior (controlled (X := ⟨A⟩) (Y := ⟨B⟩) u)
    (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨B⟩ q)

theorem operational (u : Controller A B f) (p : History A) (q : History B) :
    applied f X a prior u p q ↔ u.image p = some q :=
  Live.transport ..

theorem live (u : Controller A B f) (made : build f t = some u) (p : History A) :
    ((∃ q, (p,q) ∈ t) ↔ ∃! q, applied f X a prior u p q) ∧
      ∀ q, applied f X a prior u p q → (p,q) ∈ t := by
  have choosing := success f t u made
  simp only [operational]
  refine ⟨⟨?_,?_⟩,choosing.sound p⟩
  · rintro ⟨q,h⟩
    obtain ⟨v,hv⟩ := choosing.covers p q h
    exact ⟨v,hv,fun _ other => Option.some.inj (other.symm.trans hv)⟩
  · rintro ⟨q,h,_⟩
    exact ⟨q,choosing.sound p q h⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
