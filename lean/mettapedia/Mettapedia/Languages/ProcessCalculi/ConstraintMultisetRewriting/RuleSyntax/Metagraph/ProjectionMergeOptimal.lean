module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMerge

/-! # Exact cost of the counted projection mover
There is one merge visit per distinct key in the union. At a visit the
unit-store adapter performs exactly the missing additions or the excess
removals, never both. This realizes the lower bound for asymmetric
per-value tariffs; it does not license replacing reads with writes. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMergeOptimal
open ProjectionMoveCost (Op run removes adds cost)
open ProjectionMerge (Row Form align contents before after ordered)
variable {A : Type} [LinearOrder A]

def units (r : Row A) : List (Op A) :=
  (List.replicate (r.old-r.new_) r.atom).map Op.remove ++ (List.replicate (r.new_-r.old) r.atom).map Op.add

def expand (rows : List (Row A)) := rows.flatMap units

def volume (xs : Form A) := xs.flatMap (fun x => List.replicate x.2 x.1)

omit [LinearOrder A] in
theorem volume_exact (xs : Form A) : (volume xs : Multiset A) = contents xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [volume,List.flatMap_cons,← Multiset.coe_add,contents,List.foldr_cons] at ih ⊢
    rw [ih]; rfl

private theorem unit_run (r : Row A) (rest : Multiset A) :
    run (Multiset.replicate r.old r.atom + rest) (units r) = some (Multiset.replicate r.new_ r.atom + rest) := by
  let common := Multiset.replicate (min r.old r.new_) r.atom
  have oldEq : Multiset.replicate r.old r.atom = Multiset.replicate (r.old-r.new_) r.atom + common := by
    unfold common; rw [← Multiset.replicate_add]; congr 1; omega
  have newEq : Multiset.replicate r.new_ r.atom = Multiset.replicate (r.new_-r.old) r.atom + common := by
    unfold common; rw [← Multiset.replicate_add]; congr 1; omega
  rw [units,ProjectionMoveCost.append,oldEq,newEq,add_assoc,add_assoc]
  have sub := ProjectionMoveCost.take_all (List.replicate (r.old-r.new_) r.atom) (common+rest)
  change run (Multiset.replicate (r.old-r.new_) r.atom+(common+rest)) _ = _ at sub
  rw [sub,Option.bind_some]; exact ProjectionMoveCost.add_all _ _

theorem transfer (rows : List (Row A)) (rest : Multiset A) :
    run (contents (before rows)+rest) (expand rows) = some (contents (after rows)+rest) := by
  induction rows generalizing rest with
  | nil => simp [contents,before,after,expand,run]
  | cons r rs ih =>
    change run ((Multiset.replicate r.old r.atom + contents (before rs))+rest)
      (units r++expand rs) = some ((Multiset.replicate r.new_ r.atom + contents (after rs))+rest)
    rw [ProjectionMoveCost.append,add_assoc,unit_run,Option.bind_some]
    convert ih (Multiset.replicate r.new_ r.atom+rest) using 1 <;> ac_rfl

theorem run_merge (xs ys : Form A) : run (contents xs) (expand (align xs ys)) = some (contents ys) := by
  have h := transfer (align xs ys) 0
  obtain ⟨l,r⟩ := ProjectionMerge.columns xs ys
  simpa only [l,r,add_zero] using h

omit [LinearOrder A] in
private theorem removed (rows : List (Row A)) (a : A) :
    a ∈ removes (expand rows) ↔ ∃ r ∈ rows, r.atom = a ∧ r.new_ < r.old := by
  induction rows with
  | nil => simp [expand,removes]
  | cons r rows ih =>
    change a ∈ (removes (units r++expand rows)) ↔ _
    have head_ : a ∈ removes (units r) ↔ r.atom = a ∧ r.new_ < r.old := by
      simp [units,removes,List.mem_replicate,eq_comm,and_comm]; omega
    have append_ : removes (units r ++ expand rows) = removes (units r) + removes (expand rows) := by
      simp [removes,← Multiset.coe_add]
    rw [append_,Multiset.mem_add,head_,ih]; simp

omit [LinearOrder A] in
private theorem added (rows : List (Row A)) (a : A) :
    a ∈ adds (expand rows) ↔ ∃ r ∈ rows, r.atom = a ∧ r.old < r.new_ := by
  induction rows with
  | nil => simp [expand,adds]
  | cons r rows ih =>
    have head_ : a ∈ adds (units r) ↔ r.atom = a ∧ r.old < r.new_ := by
      simp [units,adds,List.mem_replicate,eq_comm,and_comm]; omega
    have append_ : adds (units r ++ expand rows) = adds (units r) + adds (expand rows) := by simp [adds,← Multiset.coe_add]
    change a ∈ adds (units r++expand rows) ↔ _
    rw [append_,Multiset.mem_add,head_,ih]; simp

theorem no_churn (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) (a : A)
    (erased : a ∈ removes (expand (align xs ys))) : a ∉ adds (expand (align xs ys)) := by
  intro made
  obtain ⟨p,hp,pkey,down⟩ := (removed ..).mp erased
  obtain ⟨q,hq,qkey,up⟩ := (added ..).mp made
  have nd := (ProjectionMerge.ordered_keys xs ys lx ly).imp (fun h => ne_of_lt h)
  obtain rfl := List.inj_on_of_nodup_map nd hp hq (pkey.trans qkey.symm)
  omega

theorem writes (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) :
    removes (expand (align xs ys)) = contents xs - contents ys ∧
    adds (expand (align xs ys)) = contents ys - contents xs := by
  obtain ⟨extra,rm,add⟩ := ProjectionMoveCost.exact_excess (run_merge xs ys)
  have no : extra = 0 := by
    by_contra h; obtain ⟨a,mem⟩ := Multiset.exists_mem_of_ne_zero h
    exact no_churn xs ys lx ly a (rm ▸ Multiset.mem_add.mpr (Or.inr mem)) (add ▸ Multiset.mem_add.mpr (Or.inr mem))
  simpa only [no,add_zero] using And.intro rm add

theorem optimal (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) {other : List (Op A)}
    (ok : run (contents xs) other = some (contents ys)) (add remove : A → Nat) :
    cost add remove (expand (align xs ys)) ≤ cost add remove other := by
  have v := ProjectionMoveCost.minimum_cost (volume xs) (volume ys) (by simpa only [volume_exact] using ok) add remove
  obtain ⟨rm,ins⟩ := writes xs ys lx ly
  obtain ⟨a,b⟩ := ProjectionMoveCost.plan_counts (volume xs) (volume ys)
  simpa only [cost,a,b,rm,ins,volume_exact] using v

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMergeOptimal
