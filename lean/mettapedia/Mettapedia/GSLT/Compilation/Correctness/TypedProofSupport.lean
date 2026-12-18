module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofFiles
public import Mettapedia.GSLT.Compilation.Correctness.TypedFiringSupport

/-!
# Presenting a proof with only the free types it uses

An ambient free assignment may have infinite domain. Reading a
finite part of that assignment gives an ordinary proof request.
Every successful request remains valid after restoring the full
assignment. Conversely, every typed derivation can be read from
one finite part and all its extensions, with unchanged premises,
binder telescope, witness and formation choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open TypedOccurrences (Support)
open Roots (Context free Display Family Record)

namespace Roots

def profile (F : FreeTypeContext) (xs : List String) : Context :=
  xs.filterMap fun x => (F x).map (x,·)

theorem free_profile (F : FreeTypeContext) (xs : List String) :
    free (profile F xs) = F.restrictTo xs := by
  funext x
  induction xs with
  | nil => simp [free,profile,FreeTypeContext.restrictTo]
  | cons y ys ih =>
    unfold free profile FreeTypeContext.restrictTo at *
    cases h : F y with
    | none =>
      by_cases eq : x = y
      · subst x
        simp [h,ih]
      · simp [eq,h,ih]
    | some a =>
      by_cases eq : x = y
      · subst x
        simp [h]
      · simp [eq,beq_eq_false_iff_ne.mpr eq,h,List.lookup,ih]

theorem finite_iff (F : FreeTypeContext) :
    (∃ c, F = free c) ↔ ∃ keys, F = F.restrictTo keys := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨c.map Prod.fst,?_⟩
    funext x
    by_cases h : x ∈ c.map Prod.fst
    · exact (FreeTypeContext.restrictTo_apply_of_mem _ _ _ h).symm
    · rw [FreeTypeContext.restrictTo,ite_eq_right h]
      exact List.lookup_eq_none_iff.mpr (fun p inside =>
        bne_iff_ne.mpr (fun eq => h (List.mem_map.mpr ⟨_,inside,eq.symm⟩)))
  · rintro ⟨xs,same⟩
    exact ⟨profile F xs,same.trans (free_profile ..).symm⟩

theorem displayed_iff (A : Family) :
    Nonempty (Display A) ↔ ∀ p : A.Original, ∃ keys,
      let F := (A.entry p.val).question.free
      F = F.restrictTo keys := by
  constructor
  · rintro ⟨D⟩ p
    exact (finite_iff _).mp ⟨D.context p,D.checked p⟩
  · intro each
    choose context same using fun p => (finite_iff _).mpr (each p)
    exact ⟨⟨context,same⟩⟩

end Roots

namespace Stage.Visit

open Roots (profile free_profile)

variable {A : Stage} (p : A.Visit)

def under (F : FreeTypeContext) : A.Visit :=
  {p with question := {p.question with free := F}}

def onNames (names : List String) : A.Visit := p.under (p.question.free.restrictTo names)

theorem supported (ok : p.observed) :
    ∃ keys, ∀ G, Support.Retains p.question.free G keys → (p.under G).observed := by
  obtain ⟨r,h,same⟩ := ok
  let support := Support.trace r
  refine ⟨support.names,fun G holds => ?_⟩
  let moved := support.read G holds
  exact ⟨moved.val,moved.property.symm ▸ h,
    (congrArg (List.map (ModuleReplay.record _)) moved.property).trans same⟩

theorem lift {keys : List String} (ok : (p.onNames keys).observed) : p.observed := by
  obtain ⟨_,move⟩ := (p.onNames keys).supported ok
  apply move p.question.free
  intro x _ a lookup
  exact (FreeTypeContext.restrictTo_apply_of_mem p.question.free keys x
    (FreeTypeContext.mem_of_restrictTo_eq_some lookup)).symm.trans lookup

theorem finite_iff :
    p.observed ↔ ∃ keys : List String, ∀ xs, keys ⊆ xs → (p.onNames xs).observed := by
  constructor
  · intro ok
    obtain ⟨keys,move⟩ := p.supported ok
    refine ⟨keys,fun xs h => move _ ?_⟩
    intro x member a atX
    exact (FreeTypeContext.restrictTo_apply_of_mem _ _ _ (h member)).trans atX
  · rintro ⟨xs,r⟩
    exact p.lift (r xs (List.Subset.refl _))

/-- The caller asks for a typed application without supplying the
locally chosen formations of its premises. -/
def request (xs : List String) : Record.Request :=
  Record.Request.mk (profile p.question.free xs) p.question.ambient p.question.input
    p.question.output p.before p.proof p.after

theorem named (xs : List String) (ok : (p.onNames xs).observed) :
    ∃ r : Record A, (p.request xs).names r ∧ r.data = p.onNames xs := by
  let r : Record A := ⟨profile p.question.free xs,p.onNames xs,(free_profile ..).symm,ok⟩
  have eq : r.submit = p.request xs := rfl
  exact ⟨r,eq ▸ r.submitted,rfl⟩

theorem readable_iff :
    p.observed ↔ ∃ (xs : List String) (n : Nat), ∃ r ∈ (p.request xs).issue A n,
      r.data = p.onNames xs := by
  constructor
  · intro ok
    obtain ⟨xs,sufficient⟩ := p.finite_iff.mp ok
    obtain ⟨r,submitted,eq⟩ := p.named xs (sufficient xs (List.Subset.refl _))
    obtain ⟨n,here⟩ := ((p.request xs).admitted r).mpr submitted
    exact ⟨xs,n,r,here,eq⟩
  · rintro ⟨xs,_,r,_,same⟩
    exact p.lift (same ▸ r.valid)

#print axioms Roots.displayed_iff
#print axioms supported
#print axioms finite_iff
#print axioms readable_iff

end Stage.Visit
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
