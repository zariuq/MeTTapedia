module

public import Mathlib.Data.List.Perm.Basic

/-!
# Placing a finite stock of operations at first use

Each declaration has demands, and the final client may need the
remaining operations. Keep declaration order and the original order
within each newly requested group. The observations are by occurrence,
not just by membership.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.FirstUsePlacement

variable {D O : Type*} (needs : D → O → Bool)

def group : List D → List O → List (D × List O)
  | [], _ => []
  | d :: ds, stock =>
      (d,stock.filter (needs d)) :: group ds (stock.filter (fun o => !needs d o))

def prefixOps (rows : List (D × List O)) (n : Nat) :=
  (rows.take n).flatMap Prod.snd

def required (ds : List D) (o : O) := ds.any (fun d => needs d o)

def remaining (ds : List D) (stock : List O) :=
  stock.filter (fun o => !required needs ds o)

theorem order (ds : List D) (stock : List O) :
    (group needs ds stock).map Prod.fst = ds := by
  induction ds generalizing stock <;> simp [group, *]

private theorem split (p q : O → Bool) (stock : List O) :
    (stock.filter p ++ (stock.filter (fun o => !p o)).filter q).Perm
      (stock.filter (fun o => p o || q o)) := by
  have separate := List.filter_append_perm p (stock.filter (fun o => p o || q o))
  rw [List.filter_filter,List.filter_filter] at separate
  rw [List.filter_filter]
  convert separate using 3 <;> funext o <;> cases p o <;> cases q o <;> rfl

/-- Exactly the operation occurrences used in the first n rows
have been introduced through that row, regardless of later uses. -/
theorem by_prefix (ds : List D) (stock : List O) (n : Nat) :
    (prefixOps (group needs ds stock) n).Perm (stock.filter (required needs (ds.take n))) := by
  induction ds generalizing stock n with
  | nil => simp [prefixOps, group, required]
  | cons d ds ih =>
    cases n with
    | zero => simp [prefixOps, required]
    | succ n =>
      have prior := ih (stock.filter (fun o => !needs d o)) n
      simp only [prefixOps,group,List.take_succ_cons,List.flatMap_cons] at prior ⊢
      exact (prior.append_left _).trans (split (needs d) (required needs (ds.take n)) stock)

/-- The entries reserved exclusively for the final client account
for the entire balance of the operation stock. -/
theorem all_occurrences (ds : List D) (stock : List O) :
    (prefixOps (group needs ds stock) ds.length ++ remaining needs ds stock).Perm stock := by
  have reached := by_prefix needs ds stock ds.length
  rw [List.take_length] at reached
  exact (reached.append_right _).trans (List.filter_append_perm _ _)

theorem present {o : O} (ds : List D) (stock : List O) (n : Nat) :
    o ∈ prefixOps (group needs ds stock) n ↔ o ∈ stock ∧ ∃ d ∈ ds.take n, needs d o = true := by
  rw [(by_prefix needs ds stock n).mem_iff]
  simp [required]

/-- Every legal ordering must make at least this set of operations
available by each deadline. -/
def Meets (ds : List D) (stock : List O) (installed : Nat → O → Prop) :=
  ∀ n d, d ∈ ds.take n → ∀ o ∈ stock, needs d o = true → installed n o

theorem least (ds : List D) (stock : List O) (installed : Nat → O → Prop) :
    Meets needs ds stock installed ↔
      ∀ n o, o ∈ prefixOps (group needs ds stock) n → installed n o := by
  constructor
  · intro meet n o h
    obtain ⟨there, d, pos, asked⟩ := (present needs ds stock n).mp h
    exact meet n d pos o there asked
  intro includeAll n d pos o there asked
  exact includeAll n o ((present needs ds stock n).mpr ⟨there,d,pos,asked⟩)

/-- Suppose operation o can be supplied only when the preceding
declarations have established its prerequisites. If any assignment
of available operations works, this placement works. Conversely a
failed prerequisite here cannot be remedied by moving o earlier. -/
theorem feasible (ds : List D) (stock : List O) (ready : List D → O → Prop) :
    (∃ installed, Meets needs ds stock installed ∧
      ∀ n o, installed n o → ready (ds.take (n-1)) o) ↔
    ∀ n o, o ∈ prefixOps (group needs ds stock) n → ready (ds.take (n-1)) o := by
  constructor
  · rintro ⟨installed, meet, available⟩ n o atPrefix
    exact available n o ((least needs ds stock installed).mp meet n o atPrefix)
  intro possible
  exact ⟨fun n o => o ∈ prefixOps (group needs ds stock) n,
    (least needs ds stock _).mpr (fun _ _ h => h), possible⟩

theorem repeated :
    group (fun d op : Nat => decide (op = d)) [2,3,2] [3,2,1,2] =
      [(2,[2,2]),(3,[3]),(2,[])] ∧
    remaining (fun d op : Nat => decide (op = d)) [2,3,2] [3,2,1,2] = [1] := by
  decide

theorem unavailable :
    ¬ ∃ installed, Meets (fun d op : Nat => decide (op = d)) [1,2] [1] installed ∧
      ∀ n o, installed n o → o ∈ ([1,2].take (n-1) : List Nat) := by
  rintro ⟨_,meet,ready⟩
  have early := ready 1 1 (meet 1 1 (by simp) 1 (by simp) (by decide))
  simp at early

end Mettapedia.Algorithms.FirstUsePlacement
