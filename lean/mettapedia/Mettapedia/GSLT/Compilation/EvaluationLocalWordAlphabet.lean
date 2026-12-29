module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordWireBound
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordJoinCoverage
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReadbackRun

/-! # A finite alphabet for all physical rounds

Every literal of a produced atom is either in its rule or in one of the
matched rows. Over this finite alphabet there are finitely many atoms of
bounded physical size. This also covers malformed data.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Alphabet
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (atomFreeVars)
open WireBound (weight weights)
open SetExecution (rounds consequence)
open Publication (Cmd form)
open Frames (substitute)

mutual
  def leaves : Atom → List Atom
    | .expression xs => leavesList xs
    | a => [a]
  def leavesList : List Atom → List Atom
    | [] => []
    | x :: xs => leaves x ++ leavesList xs
end

theorem leafList (xs : List Atom) : leavesList xs = xs.flatMap leaves := by
  induction xs with | nil => rfl | cons x xs ih => simp [leavesList,ih]

private theorem capture {θ : String → Atom} (a : Atom) {k} (free : k ∈ atomFreeVars a) {z} (leaf : z ∈ leaves (θ k)) :
    z ∈ leaves (substitute θ a) := by
  cases a with
  | var key => obtain rfl := List.mem_singleton.mp free; simpa using leaf
  | symbol | grounded => contradiction
  | expression xs =>
    simp only [atomFreeVars,GroundJoin.listVars] at free
    obtain ⟨x,inside,used⟩ := List.mem_flatMap.mp free
    rw [GroundJoin.sub_expr,leaves,leafList]
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem inside,capture x used leaf⟩
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem inside; simp_wf; omega

private theorem from_template (θ : String → Atom) (a : Atom) {z} (made : z ∈ leaves (substitute θ a)) :
    z ∈ leaves a ∨ ∃ k ∈ atomFreeVars a, z ∈ leaves (θ k) := by
  cases a with
  | var name => exact .inr ⟨name,List.mem_singleton_self _,by simpa using made⟩
  | symbol | grounded => exact .inl (by simpa [substitute] using made)
  | expression xs =>
    rw [GroundJoin.sub_expr,leaves,leafList] at made
    obtain ⟨a,inside,leaf⟩ := List.mem_flatMap.mp made
    obtain ⟨x,src,rfl⟩ := List.mem_map.mp inside
    rcases from_template θ x leaf with old | ⟨k,used,bound⟩
    · exact .inl (by simpa only [leaves,leafList] using List.mem_flatMap.mpr ⟨x,src,old⟩)
    · exact .inr ⟨k,by simpa only [atomFreeVars,GroundJoin.listVars] using List.mem_flatMap.mpr ⟨x,src,used⟩,bound⟩
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem src; simp_wf; omega

private theorem made_leaves {cmd rs out} (step : SetExecution.Instruction cmd rs out) {z} (mem : z ∈ leaves out) : z ∈ leaves cmd := by
  cases step with
  | plan | beta => exact mem
  | transfer name _ _ =>
    change z ∈ leaves (form "transform" [.symbol name,form "read" rs,form "make" [out]])
    simp [form,leaves,leavesList,mem]
  | apart name _ _ x y _ =>
    change z ∈ leaves (form "transform" [.symbol name,form "read" rs,form "check" [form "/=" [x,y]],form "make" [out]])
    simp [form,leaves,leavesList,mem]

theorem preserved {code rows} (good : FiniteRounds.checked code = true) (seed : Finset Atom)
    (n : Nat) (known : ∀ a ∈ seed, ∀ z ∈ leaves a, z ∈ rows) (program : ∀ a ∈ code, ∀ z ∈ leaves a, z ∈ rows) :
    ∀ a ∈ rounds (consequence (code := code)) seed n, ∀ z ∈ leaves a, z ∈ (rows : Finset Atom) := by
  induction n with
  | zero => exact known
  | succ n ih =>
    rintro a (old | ⟨f,ready,made⟩) z literal
    · exact ih a old z literal
    obtain rfl := Finset.mem_singleton.mp made
    obtain ⟨r,listed,θ,instance_⟩ := f.present
    obtain ⟨c,parsed,covered⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp good r listed)
    obtain rfl := Publication.parsed parsed
    have inCmd := made_leaves f.instruction literal
    rw [←instance_] at inCmd
    rcases from_template θ _ inCmd with orig | ⟨k,free,bound⟩
    · exact program _ listed z orig
    · have read : k ∈ atomFreeVars (.expression c.reads) := by simpa using List.all_eq_true.mp covered k free
      simp only [atomFreeVars,GroundJoin.listVars] at read
      obtain ⟨q,member,slot⟩ := List.mem_flatMap.mp read
      have actual := (Publication.ground_ports c θ (instance_.symm ▸ f.instruction)).1
      exact ih _ (ready (by change _ ∈ f.reads.toFinset; rw [actual]; exact List.mem_toFinset.mpr (List.mem_map_of_mem member))) z
        (capture q slot bound)

private def lists (alphabet : Finset Atom) : Nat → Finset (List Atom)
  | 0 => {[]}
  | n+1 => insert [] (alphabet.biUnion fun a => (lists alphabet n).image (a :: ·))

private theorem lists_spec {xs : List Atom} {n alphabet} (all : ∀ a ∈ xs, a ∈ alphabet) (length : xs.length ≤ n) : xs ∈ lists alphabet n := by
  induction n generalizing xs with
  | zero => obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega); exact Finset.mem_singleton_self _
  | succ n ih =>
    cases xs with
    | nil => exact Finset.mem_insert_self ..
    | cons x xs =>
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,all x List.mem_cons_self,
        Finset.mem_image.mpr ⟨xs,ih (fun a h => all a (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ length),rfl⟩⟩)

private def trees (alphabet : Finset Atom) : Nat → Finset Atom
  | 0 => alphabet
  | n+1 => alphabet ∪ (lists (trees alphabet n) n).image Atom.expression

private theorem positive (a : Atom) : 1 ≤ weight a := by cases a <;> simp [weight]

private theorem size_bounds (xs : List Atom) : xs.length ≤ weights xs ∧ ∀ x ∈ xs, weight x ≤ weights xs := by
  induction xs with
  | nil => simp [weights]
  | cons x xs ih =>
    have pos := positive x
    simp only [weights,List.length_cons]
    refine ⟨by omega,?_⟩
    intro a h; rcases List.mem_cons.mp h with rfl | member
    · omega
    · exact (ih.2 a member).trans (Nat.le_add_left _ _)

private theorem bounded {alphabet : Finset Atom} {a : Atom} {n} (symbols : ∀ z ∈ leaves a, z ∈ alphabet)
    (small : weight a ≤ n) : a ∈ trees alphabet n := by
  induction n generalizing a with
  | zero => have := positive a; omega
  | succ n ih =>
    cases a with
    | symbol | var | grounded => exact Finset.mem_union_left _ (symbols _ List.mem_cons_self)
    | expression xs =>
      have room : weights xs ≤ n := by change 1 + weights xs ≤ n+1 at small; omega
      obtain ⟨length,each⟩ := size_bounds xs
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨xs,lists_spec ?_ (length.trans room),rfl⟩)
      intro x mem
      exact ih (fun z used => symbols z (by simpa only [leaves,leafList] using List.mem_flatMap.mpr ⟨x,mem,used⟩))
        ((each x mem).trans room)

theorem finite_bounded (alphabet : Finset Atom) (n : Nat) :
    {a | (∀ z ∈ leaves a, z ∈ alphabet) ∧ weight a ≤ n}.Finite :=
  (trees alphabet n).finite_toSet.subset (fun _ h => bounded h.1 h.2)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Alphabet
