module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardBoundaries
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers

/-! # One critical-pair search per distinct rule-admission vector
Two disjoint count intervals can give the same Boolean answer. Retain the
first symbolic witness for each full admission vector in source rule
order. A hash collision is not key equality; the existing verified
table compares the entire vector. This is not a cache of firing answers. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardAdmissions
open StableCountGuards (eligible residual watched balanced)
open CountGuardBoundaries (Mode value)
open StableCountRuns (Law Bare Full)
open Mettapedia.Logic.Relation (Confluent)
variable {A : Type} [DecidableEq A]

def mask (rs : List (Law A)) (env : A → Nat) := rs.map (eligible (watched rs) env)

theorem mask_exact (rs : List (Law A)) (x y : A → Nat) :
    mask rs x = mask rs y ↔ ∀ r ∈ rs, eligible (watched rs) x r = eligible (watched rs) y r :=
  List.map_inj_left

/-- Every sufficient key for the ordered source admissions refines the
mask. This does not price computing the key or imply optimal runtime. -/
theorem coarsest {K : Type} (rs : List (Law A)) (key : (A → Nat) → K)
    (sound : ∀ x y, key x = key y → ∀ r ∈ rs, eligible (watched rs) x r = eligible (watched rs) y r)
    {x y : A → Nat} (same : key x = key y) : mask rs x = mask rs y := (mask_exact ..).mpr (sound x y same)

theorem same_program {rs : List (Law A)} {x y : A → Nat} (same : mask rs x = mask rs y) :
    residual rs x = residual rs y := by
  unfold residual; congr 1; exact List.filter_congr ((mask_exact ..).mp same)

def modes (rs : List (Law A)) : List (Mode A) :=
  TraceFrontiers.firstBy (fun m => mask rs (value m)) {} (CountGuardBoundaries.modes rs)

theorem distinct (rs : List (Law A)) : ((modes rs).map (fun m => mask rs (value m))).Nodup :=
  TraceFrontiers.unique_keys ..

theorem retained (rs : List (Law A)) (m : Mode A) (source : m ∈ CountGuardBoundaries.modes rs) :
    ∃ n ∈ modes rs, mask rs (value n) = mask rs (value m) := by
  let key := fun m : Mode A => mask rs (value m)
  apply List.mem_map.mp
  apply (TraceFrontiers.keys key {} _ _).mpr
  exact ⟨List.mem_map.mpr ⟨_,source,rfl⟩,by simp⟩

theorem all_modes (rs : List (Law A)) (ok : balanced rs = true) :
    (∀ m ∈ modes rs, Confluent (Bare rs (value m))) ↔ Confluent (Full rs) := by
  rw [← CountGuardBoundaries.all_modes rs ok]
  constructor
  · intro retained_ m hm; obtain ⟨n,hn,eq⟩ := retained rs m hm
    change Confluent (GroundBagConfluence.Step _); rw [← same_program eq]; exact retained_ n hn
  · intro all m hm; exact all m ((TraceFrontiers.included _ _ _).subset hm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardAdmissions
