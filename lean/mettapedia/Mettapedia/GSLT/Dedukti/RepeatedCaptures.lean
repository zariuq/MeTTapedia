module

public import Mettapedia.GSLT.Dedukti.PatternConditions
public import Mettapedia.Machines.ComparisonStrength

/-!
# Comparing repeated higher-order captures in Dedukti

Fix the variable and the number of its supplied arguments. Each
candidate has already been abstracted in the order of those arguments.
A term local to the surrounding binders can supply observations after
application. When two occurrences also supply independent function
types, compare the whole functions including their domains.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift)
open Mettapedia.Machines.ComparisonStrength

variable {θ : Theory} {k : Nat} {f g h : Term}

def openAt (f : Term) := Term.app (lift 1 0 f) (.var 0)

def openMany : Nat → Term → Term
  | 0, f => f
  | n+1, f => openMany n (openAt f)

theorem exposed (k : Nat) (f g : Term) :
    ConvApplied θ k f g ↔ Conv θ (openMany k f) (openMany k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => exact ih _ _

theorem at_arity (closed : θ.ClosedBodies) (same : Conv θ f g) (k : Nat) :
    ConvApplied θ k f g :=
  ConvApplied.right closed ((exposed k f f).mpr (.refl _)) same

structure Site where
  value : Term
  independent : Bool

def depth (k : Nat) (level : Bool) := if level then 0 else k

def tests (k : Nat) (closed : θ.ClosedBodies) : Tests Bool Site where
  agree level x y := ConvApplied θ (depth k level) x.value y.value
  equiv level := by
    refine ⟨fun x => ?_, fun {x y} same => ?_, fun {x y z} xy yz => ?_⟩
    · exact (exposed ..).mpr (.refl _)
    · exact (exposed ..).mpr (.symm _ _ ((exposed ..).mp same))
    · exact (exposed ..).mpr (.trans _ _ _ ((exposed ..).mp xy) ((exposed ..).mp yz))
  restrict := by
    intro low high x y le yes
    cases low <;> cases high
    · exact yes
    · exact at_arity closed yes k
    · contradiction
    · exact yes

/-- Keep the earliest independent site. A later local site cannot
demote the stored representative. -/
def promote (old current : Site) := current.independent && !old.independent

theorem maximal (old current : Site) :
    old.independent ≤ (keep promote old current).independent ∧
    current.independent ≤ (keep promote old current).independent := by
  obtain ⟨_,a⟩ := old
  obtain ⟨_,b⟩ := current
  cases a <;> cases b <;> simp [keep,promote]

def checks (θ : Theory) (k : Nat) (a b : Site) :=
  if a.independent && b.independent then Conv θ a.value b.value
  else ConvApplied θ k a.value b.value

def compares (θ : Theory) (k : Nat) (first : Site) (rest : List Site) :=
  ∀ pair ∈ comparisons promote first rest, checks θ k pair.1 pair.2

def supplies (θ : Theory) (k : Nat) (f : Term) (site : Site) :=
  ConvApplied θ (depth k site.independent) site.value f

variable (closed : θ.ClosedBodies)
include closed

theorem pair (a b : Site) :
    checks θ k a b ↔ compatible (tests k closed) Site.independent a b := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  cases a <;> cases b <;> rfl

theorem linear (a : Site) (rest : List Site) :
    compares θ k a rest ↔ scan (tests k closed) Site.independent promote a rest := by
  rw [← comparisons_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => pair closed _ _

theorem representative_supplies (a : Site) (rest : List Site) :
    compares θ k a rest ↔ ∀ b ∈ a :: rest,
      supplies θ k (representative promote a rest).value b :=
  (linear closed a rest).trans (scan_common _ _ _ maximal _ _)

theorem one_function (a : Site) (rest : List Site) :
    compares θ k a rest ↔ ∃ f, ∀ b ∈ a :: rest, supplies θ k f b := by
  rw [linear closed, scan_iff_exists _ _ _ maximal]
  exact ⟨fun ⟨w,ok⟩ => ⟨w.value,ok⟩,fun ⟨f,ok⟩ => ⟨⟨f,false⟩,ok⟩⟩

theorem all_pairs (a : Site) (rest : List Site) :
    compares θ k a rest ↔ ∀ b ∈ a :: rest, ∀ c ∈ a :: rest, checks θ k b c := by
  rw [linear closed, scan_iff _ _ _ (permitted_of_max _ _ maximal _ _)]
  constructor
  · intro pairs b hb c hc
    exact (pair closed b c).mpr (every_pair _ _ pairs b hb c hc)
  · intro all
    exact List.pairwise_of_forall_mem_list fun _ one _ two => (pair closed _ _).mp (all _ one _ two)

theorem reorder {a b : Site} {first second : List Site}
    (same : (a :: first).Perm (b :: second)) :
    compares θ k a first ↔ compares θ k b second := by
  rw [one_function closed,one_function closed]
  exact exists_congr fun _ => forall_congr' fun _ => imp_congr same.mem_iff Iff.rfl

end Mettapedia.GSLT.Dedukti.Captures
