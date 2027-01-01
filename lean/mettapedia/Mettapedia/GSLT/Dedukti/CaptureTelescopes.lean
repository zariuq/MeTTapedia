module

public import Mettapedia.GSLT.Dedukti.CaptureArguments
public import Mettapedia.GSLT.Dedukti.CaptureAssignment

/-!
# Comparing repeated functions in their actual telescopes

On a mixed pair the current occurrence supplies the common local
context, even for the function recovered at an earlier occurrence.
On two independent occurrences each function supplies its own
parameter domains in argument order. The comparisons reduce to the
two tests on abstracted functions, for arbitrary permutations and
numbers of skipped locals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures.Arguments

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.Machines.ComparisonStrength (keep comparisons)

variable {θ : Theory} {k : Nat}

def fresh : Nat → List Nat
  | 0 => []
  | n+1 => n :: fresh n

theorem length_fresh (k : Nat) : (fresh k).length = k := by
  induction k <;> simp [fresh, *]

theorem route_fresh (k : Nat) : route (after k) (fresh k) = id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : push k (after (k+1)) = after k := by
      funext i
      cases i with
      | zero => simp [push,after]
      | succ i => simp only [push,after]; omega
    rw [fresh,route,step,ih]

theorem at_parameters (ds : List Term) (f : Term) :
    call ds.length (fresh ds.length) f = openMany ds.length f := by
  rw [← arranged,route_fresh,length_fresh]
  exact inst_self _

/-- Each independent site has already abstracted its value in the
order of its arguments. The enclosing locals may be in another order. -/
structure Capture (k : Nat) where
  site : Site
  locals : List Term
  args : List Nat
  size : args.length = k
  distinct : args.Nodup
  bound : ∀ i ∈ args, i < locals.length
  domains : List Term
  source : site.independent → ∃ t, domains.length = k ∧ site.value = close domains t

namespace Capture

def atLocals (a : Capture k) (f : Term) :=
  close a.locals (call a.locals.length a.args f)

def atDomains (a : Capture k) :=
  close a.domains (call a.domains.length (fresh a.domains.length) a.site.value)

def test (θ : Theory) (a b : Capture k) :=
  if a.site.independent && b.site.independent then Conv θ a.atDomains b.atDomains
  else Conv θ (b.atLocals a.site.value) (b.atLocals b.site.value)

def scan (θ : Theory) : Capture k → List (Capture k) → Prop
  | _, [] => True
  | a, b :: rest => test θ a b ∧ scan θ (if promote a.site b.site then b else a) rest

variable (closed : θ.ClosedBodies) (conf : Confluent (Step θ)) (head : θ.Headed)

include closed in
theorem recover (a : Capture k) (typed : a.site.independent) : Conv θ a.atDomains a.site.value := by
  obtain ⟨t,_,value⟩ := a.source typed
  rw [atDomains,at_parameters,value]
  have equal (ds : List Term) : List.Forall₂ (Conv θ) ds ds := by
    induction ds with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.refl _) ih
  exact functions (equal _) (applied closed _ _)

include closed conf head

theorem test_iff (a b : Capture k) : test θ a b ↔ checks θ k a.site b.site := by
  unfold test checks
  split
  · next yes =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp yes
    have l := recover closed a one
    have r := recover closed b two
    exact ⟨fun h => .trans _ _ _ (.symm _ _ l) (.trans _ _ _ h r),
      fun h => .trans _ _ _ l (.trans _ _ _ h (.symm _ _ r))⟩
  · simpa only [b.size,atLocals] using under_locals (f := a.site.value) (g := b.site.value)
      closed conf head b.locals b.distinct b.bound

theorem scan_iff (a : Capture k) (rest : List (Capture k)) :
    scan θ a rest ↔ compares θ k a.site (rest.map Capture.site) := by
  induction rest generalizing a with
  | nil => simp [scan,compares,comparisons]
  | cons b rest ih =>
    rw [scan,test_iff closed conf head,ih]
    simp only [compares,List.map_cons,comparisons,List.forall_mem_cons,keep]
    split <;> exact Iff.rfl

theorem solution (a : Capture k) (rest : List (Capture k)) :
    scan θ a rest ↔ ∃ z, ∀ b ∈ a :: rest, supplies θ k z b.site := by
  rw [scan_iff closed conf head,one_function closed,← List.map_cons]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]

end Capture
end Mettapedia.GSLT.Dedukti.Captures.Arguments
