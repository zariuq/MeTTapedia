module

public import Mettapedia.Machines.GroundSchemes
public import Mettapedia.Machines.Places.MegalodonShift
public import Mettapedia.Machines.Places.DirectOpening
public import Mettapedia.Machines.Places.ContextRemoval

/-!
# Referring back to an original Megalodon term

A value represented by its original term has no unsolved metavariables.
It may still mention a free term variable. The latter requires a
separate test at a shift, a term substitution, or removal of a binder.
The comparisons below are on one immutable, canonical term dictionary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.MegalodonOrigin

open Mettapedia.Languages.Megalodon
open TermABTRefinement SourceScopeInvariant
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms (instantiateAt_of_supported closed_iff_supportedAt_zero)
open GroundSchemes

local notation "Source" => MathdataKernel.Tm

variable {N : Type}

def embedTerm (N : Type) (t : Source) : Term (Head ⊕ N) := mapHeads Sum.inl (encode t)

def reflect (p : Term (Head ⊕ N)) : Option Source := (recover p).bind decode?

theorem roundtrip (t : Source) : reflect (embedTerm N t) = some t := by
  rw [reflect,embedTerm,origin,Option.bind_some]
  exact decode_encode t

theorem same {I : Type} (number : Source → I) (canonical : Function.Injective number)
    (a b : Source) : number a = number b ↔ embedTerm N a = embedTerm N b := by
  rw [canonical.eq_iff]
  refine ⟨congrArg (embedTerm N),fun eq => ?_⟩
  have observed := congrArg reflect eq
  rwa [roundtrip,roundtrip,Option.some.injEq] at observed

theorem exact_source (d : Nat) (p : Term (Head ⊕ N)) (t : Source) :
    p = embedTerm N t ↔ ∀ v, Scheme.fill id v d p = encode t := by
  rw [← recover_iff]
  exact ⟨fun h => h.symm ▸ origin _,fun h => recover_exact _ _ h⟩

theorem assign (t : Source) (σ : N → Term (Head ⊕ N)) (d : Nat) :
    Scheme.fill Sum.inl σ d (embedTerm N t) = embedTerm N t :=
  move_unchanged (origin _) σ d

theorem scoping (t : Source) (k : Nat) : supportedAt k t ↔ Scoped k t := by
  induction t generalizing k <;> simp_all [supportedAt,Scoped]

theorem supported (t : Source) (k : Nat) :
    Term.supportedAt k (embedTerm N t) ↔ Scoped k t := by
  rw [← scoping,← supportedAt_encode]
  have eq := Delayed.BindingTrees.lift_fixed_iff k 1 (embedTerm N t)
  have old := Delayed.BindingTrees.lift_fixed_iff k 1 (encode t)
  simp only [one_ne_zero,false_or] at eq old
  rw [← eq,← old,embedTerm,← mapHeads_lift]
  exact ⟨fun h => Option.some.inj ((origin _).symm.trans
    ((congrArg recover h).trans (origin _))),fun h => congrArg (mapHeads Sum.inl) h⟩

/-- Only references in the edited region need to be considered.
All substitutions, even ones that introduce new holes, are allowed. -/
theorem substitute {t : Source} {cut : Nat} (ok : Scoped cut t)
    (x : Term (Head ⊕ N)) : Term.instantiateAt cut x (embedTerm N t) = embedTerm N t :=
  instantiateAt_of_supported _ _ _ ((supported ..).mpr ok)

theorem shift (cut amount : Nat) (t : Source) :
    Term.lift cut amount (embedTerm N t) = embedTerm N (MathdataKernel.Tm.shift cut amount t) := by
  rw [embedTerm,embedTerm,encode_shift,mapHeads_lift]

theorem skip_iff {amount : Nat} (pos : 0 < amount) (cut : Nat) (t : Source) :
    Term.lift cut amount (embedTerm N t) = embedTerm N t ↔ Scoped cut t := by
  rw [shift,← same id Function.injective_id]
  exact MegalodonShift.fixed pos _ _

theorem no_surrounding_values (t : Source) :
    (∀ σ, Term.substituteMany σ (embedTerm N t) = embedTerm N t) ↔ Scoped 0 t := by
  constructor
  · intro all
    apply (skip_iff (N := N) (amount := 1) (by decide) 0 _).mp
    rw [ShiftOrigin.as_map]
    exact all _
  · intro ok σ
    have empty : SupportShape.support (embedTerm N t) = [] := by
      have ready := (supported (N := N) t 0).mpr ok
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i used
      rw [ContextRemoval.used] at used
      have closed := (closed_iff_supportedAt_zero _).mpr ready
      rw [closed i] at used
      contradiction
    exact SupportShape.closed _ empty σ

theorem ground_open :
    reflect (embedTerm Unit (.db 0)) = some (.db 0) ∧
    Term.instantiateAt 0 (embedTerm Unit (.prim 0)) (embedTerm Unit (.db 0)) ≠ embedTerm Unit (.db 0) ∧
    Scheme.fill Sum.inl (fun _ => .idx 5) 1 (embedTerm Unit (.db 0)) = embedTerm Unit (.db 0) := by
  refine ⟨roundtrip _,?_,assign ..⟩
  intro eq
  cases eq

theorem applied_hole :
    let p : Term (Head ⊕ Unit) := .node (.inr ()) (.cons 0 (.idx 0) .nil)
    reflect p = none ∧ Scheme.fill id (fun _ => .idx 0) 1 p = .idx 0 ∧
      Scheme.fill id (fun _ => .idx 1) 1 p = .idx 1 := by
  exact ⟨rfl,rfl,rfl⟩

end Mettapedia.Machines.Places.MegalodonOrigin
