module

public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.TierZero.ScopedFlat

/-! # The cost of re-entering a shared premise

At height zero there is one axiom. At each successor the only rule requires
two occurrences of the previous judgment. A graph may cite the same earlier
node twice. An explicit frame has to finish both pending goals. The measures
below count rule entries and graph nodes, excluding the cost of term equality,
addresses, storage, and return instructions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Sharing
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.Scoped
open Frames

abbrev theory : Theory where
  Decl := Unit
  J := Nat
  Rule := Nat
  lookupLocal _ _ := none
  instanceAt _ n := some (match n with
    | 0 => ([],0)
    | m+1 => ([([],m),([],m)],m+1))

def goal (n : Nat) : Sequent theory := ([],n)

def dag : Nat → Graph theory
  | 0 => [(.applyRule 0,[],[])]
  | n+1 => dag n ++ [(.applyRule (n+1),[],[.node n,.node n])]

theorem dag_size (n : Nat) : (dag n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dag,ih]

theorem dag_cache (n : Nat) :
    run (P := presentation theory) [] [] (dag n) = some ((List.range (n+1)).map goal) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dag,run_append (P := presentation theory),ih]
    rw [List.range_succ (n := n+1)]
    simp [run,presentation,theory,discharge,lookup,goal,under]

theorem dag_accepts (n : Nat) : checkGraph [] (dag n) (.node n) (goal n) = true := by
  unfold checkGraph check
  rw [dag_cache n]
  simp [lookup]

def weight : Nat → Nat
  | 0 => 1
  | n+1 => 2 * weight n + 1

theorem weight_closed (n : Nat) : weight n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ _ (n+1),← ih,weight]; omega

def pending (gs : List (Sequent theory)) := (gs.map fun g => weight g.2).sum
def work (st : Stack theory) := (st.map pending).sum

def entries : List (Command Nat) → Nat
  | [] => 0
  | .ret :: cs => entries cs
  | .enter _ :: cs => entries cs + 1

private theorem instance_cost {g : Sequent theory} {r : Source Nat} {ps : List (Sequent theory)}
    (ok : premises [] g r = some ps) : weight g.2 = pending ps + 1 := by
  obtain ⟨Γ,j⟩ := g
  cases r with
  | citation i => simp [premises] at ok
  | inference reason =>
    cases reason with
    | localAt i => simp [premises,presentation,theory] at ok
    | applyRule n =>
      cases n with
      | zero =>
        simp [premises,presentation,theory] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rfl
      | succ n =>
        simp [premises,presentation,theory] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp [weight,pending,under]; omega

private theorem conservation {before after : Stack theory} {cs : List (Command Nat)}
    (ok : exec [] before cs = some after) : work before = entries cs + work after := by
  induction cs generalizing before with
  | nil => cases ok; simp [entries]
  | cons c cs ih =>
    cases before with
    | nil => cases c <;> simp [exec,step] at ok
    | cons gs k =>
      cases gs with
      | nil =>
        cases c with
        | enter => simp [exec,step] at ok
        | ret =>
          have rest := ih (by simpa [exec,step] using ok : exec [] k cs = some after)
          simpa [work,pending,entries] using rest
      | cons g gs =>
        cases c with
        | ret => simp [exec,step] at ok
        | enter r =>
          cases hp : premises [] g r with
          | none => simp [exec,step,hp] at ok
          | some ps =>
            have rest := ih (by simpa [exec,step,hp] using ok :
              exec [] (ps :: gs :: k) cs = some after)
            have cost := instance_cost hp
            simp only [work,List.map_cons,List.sum_cons] at rest ⊢
            simp only [pending,List.map_cons,List.sum_cons, entries] at *
            omega

/-- Every accepting tape pays for both children each time it re-enters a node. -/
theorem frame_entries (n : Nat) {cs : List (Command Nat)}
    (ok : exec (T := theory) [] [[goal n]] cs = some []) : entries cs + 1 = 2^(n+1) := by
  have eq := conservation ok
  simp [work,pending,goal] at eq
  rw [← eq,weight_closed]

theorem comparison (n : Nat) :
    (dag n).length = n+1 ∧ checkGraph [] (dag n) (.node n) (goal n) = true ∧
    (∃ cs, exec (T := theory) [] [[goal n]] cs = some []) ∧
    ∀ cs, exec (T := theory) [] [[goal n]] cs = some [] → entries cs + 1 = 2^(n+1) :=
  ⟨dag_size n, dag_accepts n, (frames_iff_graph [] (goal n)).mpr ⟨_,_,dag_accepts n⟩,
    fun _ => frame_entries n⟩

/-- A fixed table of ground rows can produce only labels appearing as conclusions
in that table or present in the input library. No bound on run length is needed. -/
theorem output_in_image {rows : Flat.Image (Sequent theory)} {s : Sequent theory}
    (d : Derivable (Flat.machine rows) [] s) :
    s.2 ∈ rows.filterMap (fun entry => entry.map fun row => row.2.2) := by
  refine Derivable.rec (P := Flat.machine rows) (hyps := [])
    (motive := fun q _ => q.2 ∈ rows.filterMap (fun entry => entry.map fun row => row.2.2))
    (fun m => False.elim (List.not_mem_nil m)) ?_ d
  rintro ⟨i⟩ _ ps c hit _ _
  change rows[i]?.join = some (ps,c) at hit
  cases h : rows[i]? with
  | none => simp [h] at hit
  | some entry =>
    have same : entry = some (ps,c) := by simpa [h] using hit
    subst entry
    exact List.mem_filterMap.mpr ⟨some (ps,c),List.mem_of_getElem? h,rfl⟩

/-- This finitely presented infinite guest has no complete fixed finite ground
image. This says nothing against finite schematic instruction sets. -/
theorem no_complete_fixed_image (rows : Flat.Image (Sequent theory)) :
    ∃ n, Derives theory [] (goal n) ∧ ¬ ∃ tape root,
      check (P := Flat.machine rows) [] (Flat.code rows tape) root (goal n) = true := by
  let outputs := rows.filterMap fun entry => entry.map fun row => row.2.2
  obtain ⟨n,missing⟩ := outputs.toFinset.exists_notMem
  refine ⟨n,(graph_iff (T := theory) [] _).mp ⟨_,_,dag_accepts n⟩,?_⟩
  rintro ⟨tape,root,ok⟩
  exact missing (List.mem_toFinset.mpr (output_in_image (check_sound ok)))


end Mettapedia.Logic.TierZero.Scoped.Sharing
