module

public import Mettapedia.Machines.ResumableRegion
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StoredBinders

/-!
# Removing one matching declaration through literal edits

A script has no privileged access to a representative. Its observation
is the bag of alpha-classes. The target deletes one member of a class
if present and otherwise leaves the bag alone. This is a sequential
experiment over an isolated store, not an atomic concurrent deletion.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.AdaptiveRemoval

open scoped Classical
open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.Nominal
open Atlas.StoredBinders
open Mettapedia.Machines (MachineCore)

variable {S : Signature} [DecidableEq S.Srt] {s : S.Srt}

/-- Even interspersing additions cannot couple two different spelling counts. -/
theorem coordinate (ops : List (Op S s)) (x : Raw S s) {a b : Store S s}
    (same : a.count x = b.count x) :
    (run .literal ops a).count x = (run .literal ops b).count x := by
  induction ops generalizing a b with
  | nil => exact same
  | cons op ops ih =>
    apply ih
    cases op with
    | add y => simp [Atlas.StoredBinders.apply, Multiset.count_cons, same]
    | remove y =>
      by_cases eq : x = y
      · subst y
        simp [Atlas.StoredBinders.apply, Multiset.count_erase_self, same]
      · simp [Atlas.StoredBinders.apply, Multiset.count_erase_of_ne eq, same]

def Removes (x : Raw S s) (edit : Store S s → Store S s) : Prop :=
  ∀ a, classes (edit a) = (classes a).erase (Alpha.mk x)

/-- A fixed script works uniformly exactly for singleton spelling classes. -/
theorem fixed_iff (x : Raw S s) :
    (∃ ops, Removes x (run .literal ops)) ↔ ∀ y, AlphaEq x y → x = y := by
  constructor
  · rintro ⟨ops,good⟩ y renamed
    by_contra ne
    have same := Alpha.mk_eq_mk.mpr renamed
    have goneX : run .literal ops {x} = 0 := by
      simpa [classes] using good {x}
    have goneY : run .literal ops {y} = 0 := by
      simpa [classes, same] using good {y}
    have goneBoth : run .literal ops {x,y} = 0 := by
      apply Multiset.ext.mpr
      intro z
      by_cases h : z = y
      · rw [← goneY]
        exact coordinate ops z (by simp [h, ne, Ne.symm ne])
      · rw [← goneX]
        exact coordinate ops z (by
          change (x ::ₘ y ::ₘ (0 : Store S s)).count z = _
          rw [Multiset.cons_swap, Multiset.count_cons]
          simp [h])
    have goal := good {x,y}
    rw [goneBoth] at goal
    simp [classes,same] at goal
  · intro only
    refine ⟨[.remove x], fun a => ?_⟩
    change (a.erase x).map Alpha.mk = (a.map Alpha.mk).erase (Alpha.mk x)
    by_cases h : x ∈ a
    · exact Multiset.map_erase_of_mem _ a h
    · rw [Multiset.erase_of_notMem h,Multiset.erase_of_notMem]
      intro mem
      obtain ⟨y,hy,eq⟩ := Multiset.mem_map.mp mem
      exact h (only y (Alpha.mk_eq_mk.mp eq.symm) ▸ hy)

/-- A controller sees the class bag before choosing each literal edit.
State may contain arbitrary prior observations and an unbounded strategy.
Returning none stops. Fuel counts attempted edits, including misses. -/
abbrev Policy (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (State : Type) :=
  State → Multiset (Alpha S s) → Option (Op S s × State)

variable {State : Type} (policy : Policy S s State)

noncomputable abbrev controller : MachineCore (State × Store S s) where
  State := State × Store S s
  load := id
  step st := (policy st.1 (classes st.2)).map fun (op,next) =>
    (next, Atlas.StoredBinders.apply .literal op st.2)

/-- The observer sees the store. A later slice starts at the retained
machine state, with exactly the debit of the previous attempts. -/
noncomputable def play (n : ℕ) (z : State) (a : Store S s) : Store S s :=
  ((controller policy).runSlice n (z,a)).1.2

theorem play_succ (n : ℕ) (z : State) (a : Store S s) :
    play policy (n+1) z a =
      match policy z (classes a) with
      | none => a
      | some (op,z') => play policy n z' (Atlas.StoredBinders.apply .literal op a) := by
  unfold play
  rw [MachineCore.runSlice]
  cases h : policy z (classes a) <;> simp [controller,h]

/-- Follow the observations of one extra, as yet unmentioned,
representative. Record only the attempted deletions on this path. -/
noncomputable def probes (c : Alpha S s) : ℕ → State → Store S s → List (Raw S s)
  | 0, _, _ => []
  | n+1, z, a =>
    match policy z (c ::ₘ classes a) with
    | none => []
    | some (.add y,z') => probes c n z' (y ::ₘ a)
    | some (.remove y,z') => y :: probes c n z' (a.erase y)

theorem probe_bound (c : Alpha S s) (n : ℕ) (z : State) (a : Store S s) :
    (probes policy c n z a).length ≤ n := by
  induction n generalizing z a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [probes]
    split
    · exact Nat.zero_le _
    · exact Nat.le_succ_of_le (ih _ _)
    · exact Nat.succ_le_succ (ih _ _)

theorem survives (c : Alpha S s) (n : ℕ) (z : State) (a : Store S s)
    (x : Raw S s) (same : Alpha.mk x = c)
    (untouched : x ∉ probes policy c n z a) :
    x ∈ play policy n z (x ::ₘ a) := by
  induction n generalizing z a with
  | zero => exact Multiset.mem_cons_self _ _
  | succ n ih =>
    rw [play_succ, classes, Multiset.map_cons, same]
    rw [probes] at untouched
    change x ∈ (match policy z (c ::ₘ classes a) with
      | none => x ::ₘ a
      | some (op,z') => play policy n z' (Atlas.StoredBinders.apply .literal op (x ::ₘ a)))
    cases h : policy z (c ::ₘ classes a) with
    | none => exact Multiset.mem_cons_self _ _
    | some out =>
      obtain ⟨op,z'⟩ := out
      rw [h] at untouched
      cases op with
      | add y =>
        change x ∈ play policy n z' (y ::ₘ x ::ₘ a)
        rw [Multiset.cons_swap]
        exact ih z' _ untouched
      | remove y =>
        have ne : x ≠ y := fun e => untouched (List.mem_cons.mpr (.inl e))
        change x ∈ play policy n z' ((x ::ₘ a).erase y)
        rw [Multiset.erase_cons_tail _ ne]
        exact ih z' _ (fun h => untouched (List.mem_cons_of_mem _ h))

theorem menu_required (x : Raw S s) (n : ℕ) (z : State) (correct : Removes x (play policy n z)) :
    ∀ y, AlphaEq x y → y ∈ probes policy (Alpha.mk x) n z 0 := by
  intro y renamed
  have same := Alpha.mk_eq_mk.mpr renamed
  by_contra absent
  have witness := survives policy _ _ _ _ y same.symm absent
  have empty : play policy n z {y} = 0 := by simpa [classes, same] using correct {y}
  exact (Multiset.notMem_zero y) (empty ▸ witness)

/-- Try the next spelling only if the previous deletion missed.
Only the size of the observed bag is used as feedback. -/
def search (S : Signature) [DecidableEq S.Srt] (s : S.Srt) :
    Policy S s (List (Raw S s) × Option ℕ)
  | ([],_), _ => none
  | (y :: rest,last), seen =>
    if last.getD seen.card = seen.card then some (.remove y, rest, some seen.card)
    else none

theorem stop_after_hit (n : ℕ) (rest : List (Raw S s)) {x : Raw S s} {a : Store S s}
    (hit : x ∈ a) :
    play (search S s) n (rest,some a.card) (a.erase x) = a.erase x := by
  have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hit⟩
  have ne : a.card ≠ (a.erase x).card := by
    rw [Multiset.card_erase_of_mem hit, Nat.pred_eq_sub_one]
    omega
  cases n with
  | zero => rfl
  | succ n => cases rest <;> simp [play_succ, search, classes, ne]

def Covered (x : Raw S s) (menu : List (Raw S s)) (a : Store S s) : Prop :=
  Alpha.mk x ∈ classes a → ∃ y ∈ menu, y ∈ a

theorem search_exact (x : Raw S s) (menu : List (Raw S s))
    (eligible : ∀ y ∈ menu, AlphaEq x y) (a : Store S s) (covers : Covered x menu a)
    (last : Option ℕ) (ready : last.getD a.card = a.card)
    (n : ℕ) (enough : menu.length ≤ n) :
    classes (play (search S s) n (menu,last) a) = (classes a).erase (Alpha.mk x) := by
  induction menu generalizing n last with
  | nil =>
    have absent : Alpha.mk x ∉ classes a := by
      intro present
      obtain ⟨_,impossible,_⟩ := covers present
      cases impossible
    rw [Multiset.erase_of_notMem absent]
    cases n <;> rfl
  | cons y rest ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have here : search S s (y :: rest,last) (classes a) =
          some (.remove y, rest, some a.card) := by simp [search, classes, ready]
      rw [play_succ,here]
      change classes (play (search S s) n (rest,some a.card) (a.erase y)) = _
      by_cases hit : y ∈ a
      · rw [stop_after_hit n rest hit, classes, Multiset.map_erase_of_mem _ a hit,
          Alpha.mk_eq_mk.mpr (eligible y List.mem_cons_self)]
        rfl
      · rw [Multiset.erase_of_notMem hit]
        refine ih (fun z hz => eligible z (List.mem_cons_of_mem _ hz)) ?_ _ rfl n
          (Nat.le_of_succ_le_succ enough)
        intro present
        obtain ⟨z,hz,mem⟩ := covers present
        rcases List.mem_cons.mp hz with rfl | later
        · exact (hit mem).elim
        · exact ⟨z,later,mem⟩

/-- Bounded adaptive deletion works exactly when a menu of the given
size contains every spelling in the target class. -/
theorem adaptive_iff (x : Raw S s) (n : ℕ) :
    (∃ (Z : Type) (P : Policy S s Z) (z : Z), Removes x (play P n z)) ↔
      ∃ menu : List (Raw S s), menu.length ≤ n ∧ ∀ y, AlphaEq x y → y ∈ menu := by
  constructor
  · rintro ⟨Z,P,z,correct⟩
    exact ⟨_,probe_bound P _ n z 0,menu_required P x n z correct⟩
  · rintro ⟨menu,small,all⟩
    let tries := menu.filter (fun y => decide (Alpha.mk x = Alpha.mk y))
    refine ⟨_,search S s,(tries,none),fun a => search_exact x tries ?_ a ?_ none rfl n
      ((List.length_filter_le _ _).trans small)⟩
    · intro y mem
      exact Alpha.mk_eq_mk.mp (of_decide_eq_true (List.mem_filter.mp mem).2)
    · intro present
      obtain ⟨y,hy,eq⟩ := Multiset.mem_map.mp present
      exact ⟨y,List.mem_filter.mpr
        ⟨all y (Alpha.mk_eq_mk.mp eq.symm),decide_eq_true eq.symm⟩,hy⟩

section Identity

open Mettapedia.OSLF.Binding.Nominal.Controls

theorem same_identity (i : ℕ) : AlphaEq (ident 0) (ident i) := by
  have h := AlphaEq.swap_smul_of_notMem_free (ident 0) (b := Controls.star)
    (m := 0) (n := i) (by simp [ident,free_lam_id]) (by simp [ident,free_lam_id])
  apply AlphaEq.symm
  have moved : Perm.swap Controls.star 0 i • ident 0 = ident i := by
    change ident ((Perm.swap Controls.star 0 i) Controls.star 0) = ident i
    rw [Perm.swap_apply_same, Equiv.swap_apply_left]
  rwa [moved] at h

theorem spelling_injective : Function.Injective ident := by
  intro i j eq
  have observed := congrArg Raw.occurs eq
  simp [ident, lam, var, Raw.occurs, RawArgs.occurs, Names.atoms, Controls.star] at observed
  exact congrArg Atom.name observed

theorem no_uniform_bound (n : ℕ) :
    ¬ ∃ (Z : Type) (P : Policy lamSig Controls.star Z) (z : Z),
      Removes (ident 0) (play P n z) := by
  intro program
  obtain ⟨menu,_,covers⟩ := (adaptive_iff _ _).mp program
  obtain ⟨_,⟨i,rfl⟩,absent⟩ :=
    (Set.infinite_range_of_injective spelling_injective).exists_notMem_finset menu.toFinset
  exact absent (List.mem_toFinset.mpr (covers _ (same_identity i)))

end Identity

open Mettapedia.OSLF.Binding.Nominal.Controls

private theorem body_is_atom (u : Tm) (π : Perm lamSig.Srt) (k : ℕ)
    (h : AlphaEq (.atom k) (π • u)) : ∃ i, u = var i := by
  cases u with
  | atom i => exact ⟨i,rfl⟩
  | op _ _ =>
    rw [Raw.smul_op] at h
    cases h

theorem identity_shape {y : Tm} (same : AlphaEq (ident 0) y) : ∃ i, y = ident i := by
  have closed := same.free_eq
  unfold ident lam var at same closed
  cases same with
  | op _ args =>
    cases args with
    | @cons _ _ _ _ ys _ u _ more L body _ =>
      obtain ⟨cs,fresh⟩ := Names.exists_freshFor _ L
      have opened := body cs fresh
      have unique (t : RawArgs lamSig []) : t = .nil := by cases t; rfl
      obtain rfl := unique more
      cases ys with
      | cons i rest =>
        cases rest
        obtain ⟨j,rfl⟩ := body_is_atom u _ _ opened
        have eq : j = i := by
          simp [var,Raw.free,RawArgs.free,Names.atoms,Controls.star] at closed
          have mem : (⟨(),j⟩ : Atom Unit) ∈ ({⟨(),i⟩} : Finset (Atom Unit)) :=
            Finset.sdiff_eq_empty_iff_subset.mp closed.symm (Finset.mem_singleton_self _)
          exact congrArg Atom.name (Finset.mem_singleton.mp mem)
        subst j
        exact ⟨i,rfl⟩

/-- Search in name order. The first quote also tells us if the class
is absent, so even absence is a genuine stopping state. -/
noncomputable def seek : Policy lamSig Controls.star (ℕ × Option ℕ) :=
  fun (i,last) seen =>
    if last.getD seen.card = seen.card ∧ Alpha.mk (ident 0) ∈ seen then
      some (.remove (ident i), i+1, some seen.card)
    else none

abbrev start : ℕ × Option ℕ := (0,none)

theorem seek_next (a : Store lamSig Controls.star) {i : ℕ} {last : Option ℕ}
    (ready : last.getD a.card = a.card) (found : Alpha.mk (ident 0) ∈ classes a) :
    (controller seek).step ((i,last),a) =
      some ((i+1,some a.card),a.erase (ident i)) := by
  have eq : (classes a).card = a.card := Multiset.card_map _ _
  simp [controller, seek, eq, ready, found, Atlas.StoredBinders.apply]

private theorem slice_step {X : Type} (M : MachineCore X) {a b : M.State} (h : M.step a = some b)
    (n : ℕ) : M.runSlice (n+1) a = ((M.runSlice n b).1,(M.runSlice n b).2 + 1) := by
  rw [MachineCore.runSlice, h]

theorem misses (a : Store lamSig Controls.star) (n : ℕ)
    (found : Alpha.mk (ident 0) ∈ classes a)
    (earlier : ∀ j < n, ident j ∉ a) :
    ∃ last : Option ℕ, last.getD a.card = a.card ∧
      (controller seek).runSlice n (start,a) = (((n,last),a),n) := by
  induction n with
  | zero => exact ⟨none,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨last,ready,eq⟩ := ih (fun j lt => earlier j (Nat.lt_succ_of_lt lt))
    refine ⟨some a.card,rfl,?_⟩
    rw [MachineCore.runSlice_add, eq]
    have step := slice_step (controller seek) (seek_next a (i := n) ready found) 0
    rw [Multiset.erase_of_notMem (earlier n (Nat.lt_succ_self _))] at step
    simp only [step]
    rfl

/-- At the least matching name i we pay i unsuccessful attempts and
one success. No larger budget deletes another copy. -/
theorem first_hit (a : Store lamSig Controls.star) (i : ℕ)
    (hit : ident i ∈ a) (earlier : ∀ j < i, ident j ∉ a) (more : ℕ) :
    (controller seek).runSlice (i + 1 + more) (start,a) =
      (((i+1, some a.card), a.erase (ident i)), i+1) := by
  have found : Alpha.mk (ident 0) ∈ classes a :=
    Multiset.mem_map.mpr ⟨ident i,hit,(Alpha.mk_eq_mk.mpr (same_identity i)).symm⟩
  obtain ⟨last,ready,eq⟩ := misses a i found earlier
  have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hit⟩
  have ne : a.card ≠ (classes (a.erase (ident i))).card := by
    rw [classes, Multiset.card_map, Multiset.card_erase_of_mem hit, Nat.pred_eq_sub_one]
    omega
  have final : (controller seek).step ((i+1,some a.card),a.erase (ident i)) = none := by
    simp [controller, seek, ne]
  rw [Nat.add_assoc, MachineCore.runSlice_add, eq, Nat.add_comm 1]
  have step := slice_step (controller seek) (seek_next a (i := i) ready found) more
  rw [MachineCore.runSlice_of_final _ _ final] at step
  simp only [step]

/-- No common deadline, but a finite stopping time on every store.
Resuming in stages uses the existing additive paid-slice law. -/
theorem pointwise (a : Store lamSig Controls.star) :
    ∃ n : ℕ, ∀ extra : ℕ,
      let cut := (controller seek).runSlice (n + extra) (start,a)
      (controller seek).step cut.1 = none ∧ cut.2 = n ∧
        classes cut.1.2 = (classes a).erase (Alpha.mk (ident 0)) := by
  by_cases found : Alpha.mk (ident 0) ∈ classes a
  · have existsName : ∃ i, ident i ∈ a := by
      obtain ⟨y,mem,eq⟩ := Multiset.mem_map.mp found
      obtain ⟨i,rfl⟩ := identity_shape (Alpha.mk_eq_mk.mp eq.symm)
      exact ⟨i,mem⟩
    let i := Nat.find existsName
    have hit : ident i ∈ a := Nat.find_spec existsName
    refine ⟨i+1, fun extra => ?_⟩
    rw [first_hit a i hit (fun j lt => Nat.find_min existsName lt) extra]
    have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hit⟩
    have ne : a.card ≠ (classes (a.erase (ident i))).card := by
      rw [classes, Multiset.card_map, Multiset.card_erase_of_mem hit, Nat.pred_eq_sub_one]
      omega
    refine ⟨?_,rfl,?_⟩
    · simp [controller, seek, ne]
    · change (a.erase (ident i)).map Alpha.mk = _
      rw [Multiset.map_erase_of_mem _ a hit, Alpha.mk_eq_mk.mpr (same_identity i)]
      rfl
  · have terminal : (controller seek).step (start,a) = none := by simp [controller, seek, found]
    refine ⟨0,fun extra => ?_⟩
    rw [MachineCore.runSlice_of_final _ _ terminal]
    exact ⟨terminal,rfl,(Multiset.erase_of_notMem found).symm⟩

/-- Every proposed uniform deadline can actually expire on a one-entry
store, with the next attempt both enabled and successful. -/
theorem one_more (n : ℕ) :
    let a : Store lamSig Controls.star := {ident n}
    play seek n start a = a ∧ play seek (n+1) start a = 0 := by
  intro a
  have found : Alpha.mk (ident 0) ∈ classes a :=
    Multiset.mem_map.mpr ⟨ident n, Multiset.mem_singleton_self _, (Alpha.mk_eq_mk.mpr (same_identity n)).symm⟩
  have earlier : ∀ j < n, ident j ∉ a := fun j lt mem =>
    (Nat.ne_of_lt lt) (spelling_injective (Multiset.mem_singleton.mp mem))
  obtain ⟨_,_,eq⟩ := misses a n found earlier
  constructor
  · rw [play, eq]
  · have step := first_hit a n (Multiset.mem_singleton_self _) earlier 0
    rw [play,step]
    exact Multiset.erase_singleton _

end Mettapedia.Languages.MeTTa.PrimeComparisons.AdaptiveRemoval
