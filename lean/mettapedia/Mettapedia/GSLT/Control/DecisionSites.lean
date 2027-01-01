module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ProgressDeadlines

/-!
# When can a strategy instruction be omitted?

At a decision site one named instruction replaces a default row. The
state can include a history, a clock, a return stack and partial inputs.
The row reports an observation and an ordered list of occurrences.
Changing the time of a publication, its multiplicity, or a suspended
result can therefore have consequences even at equal destinations.

Ask on the original relation whether a particular instruction ever
changes a row. These queries give the unique least set of instructions
preserving all rows through the requested depth, at every starting state
of interest. Each deletion changes only its own sites. No commutation or
independence between later effects is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.DecisionSites

open Mettapedia.GSLT.InevitableObservation
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

variable {X E V K : Type*}

structure Row (X E V : Type*) where
  report : V
  moves : List (E × X)

abbrev System (X E V : Type*) := X → Row X E V

variable (r s : System X E V)

/-- A path chooses occurrences by their position, counting duplicates.
A missing position differs from a row reporting an empty answer. -/
def follow (x : X) : List ℕ → Option (Row X E V)
  | [] => some (r x)
  | i :: rest => (r x).moves[i]?.bind fun e => follow e.2 rest

def SameThrough (depth : ℕ) (x : X) :=
  ∀ path : List ℕ, path.length < depth → follow r x path = follow s x path

def step (x y : X) := ∃ e, (e,y) ∈ (r x).moves

theorem same_zero (x : X) : SameThrough r s 0 x := by simp [SameThrough]

theorem same_succ (n : ℕ) (x : X) :
    SameThrough r s (n+1) x ↔ r x = s x ∧ ∀ y, step r x y → SameThrough r s n y := by
  constructor
  · intro h
    have row : r x = s x := Option.some.inj (h [] (by simp))
    refine ⟨row,?_⟩
    rintro y ⟨e,mem⟩ path short
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    simpa only [follow,← row,atIndex,Option.bind_some] using
      h (i :: path) (by simpa using short)
  · rintro ⟨row,child⟩ (_ | ⟨i,path⟩) short
    · simp [follow,row]
    rw [follow,follow,← row]
    cases slot : (r x).moves[i]? with
    | none => rfl
    | some edge =>
      exact child edge.2 ⟨edge.1,List.mem_iff_getElem?.mpr ⟨i,slot⟩⟩ path (by simpa using short)

/-- A first difference has a witness on the original relation. We do
not need to run the modified system beyond that point. -/
theorem first_difference (n : ℕ) (x : X) :
    ¬ SameThrough r s (n+1) x ↔ MayWithin (step r) (fun y => r y ≠ s y) n x := by
  induction n generalizing x with
  | zero => simp [same_succ,same_zero,MayWithin]
  | succ n ih =>
    rw [same_succ]
    simp only [not_and_or,not_forall,exists_prop,MayWithin,ih]

/-- At each state, the choice of whether to use the instruction is local.
Its effects and every subsequent site can depend on the entire state. -/
structure Catalogue (X E V K : Type*) where
  base : System X E V
  offer : X → Option (K × Row X E V)

namespace Catalogue

variable (d : Catalogue X E V K)

def original (x : X) :=
  ((d.offer x).map Prod.snd).getD (d.base x)

noncomputable def restrict (keep : Set K) (x : X) : Row X E V := by
  classical
  exact match d.offer x with
    | none => d.base x
    | some (k,row) => if k ∈ keep then row else d.base x

def changes (k : K) (x : X) :=
  ∃ row, d.offer x = some (k,row) ∧ row ≠ d.base x

theorem differs (keep : Set K) (x : X) :
    d.original x ≠ d.restrict keep x ↔ ∃ k, d.changes k x ∧ k ∉ keep := by
  classical
  cases h : d.offer x with
  | none => simp [original,restrict,h,changes]
  | some p =>
    obtain ⟨k,row⟩ := p
    by_cases keepIt : k ∈ keep <;> simp [original,restrict,h,changes,keepIt]

theorem omission (keep : Set K) (n : ℕ) (x : X) :
    ¬ SameThrough d.original (d.restrict keep) (n+1) x ↔
      ∃ k, MayWithin (step d.original) (d.changes k) n x ∧ k ∉ keep := by
  rw [first_difference]
  constructor
  · intro path
    induction n generalizing x with
    | zero =>
      obtain ⟨k,changed,missing⟩ := (d.differs keep x).mp path
      exact ⟨k,changed,missing⟩
    | succ n ih =>
      rcases path with hit | ⟨y,edge,rest⟩
      · obtain ⟨k,changed,missing⟩ := (d.differs keep x).mp hit
        exact ⟨k,Or.inl changed,missing⟩
      · obtain ⟨k,hit,missing⟩ := ih y rest
        exact ⟨k,Or.inr ⟨y,edge,hit⟩,missing⟩
  · rintro ⟨k,path,missing⟩
    exact path.map (fun h => h) fun h => (d.differs keep _).mpr ⟨k,h,missing⟩

/-- Only sites whose next row can be observed are relevant. At depth
zero the requested observation includes the initial row. -/
def needed (roots : Set X) (n : ℕ) : Set K :=
  {k | ∃ x ∈ roots, MayWithin (step d.original) (d.changes k) n x}

theorem preserves_iff (roots : Set X) (n : ℕ) (keep : Set K) :
    (∀ x ∈ roots, SameThrough d.original (d.restrict keep) (n+1) x) ↔
      d.needed roots n ⊆ keep := by
  constructor
  · rintro h k ⟨x,mem,path⟩
    by_contra miss
    exact (d.omission keep n x).mpr ⟨k,path,miss⟩ (h x mem)
  · intro sub x mem
    by_contra changed
    obtain ⟨k,path,miss⟩ := (d.omission keep n x).mp changed
    exact miss (sub ⟨x,mem,path⟩)

theorem least (roots : Set X) (n : ℕ) :
    IsLeast {keep | ∀ x ∈ roots, SameThrough d.original (d.restrict keep) (n+1) x}
      (d.needed roots n) := by
  exact ⟨(d.preserves_iff roots n _).mpr (Set.Subset.refl _),
    fun _ h => (d.preserves_iff roots n _).mp h⟩

theorem deeper (roots : Set X) {n m : ℕ} (le : n ≤ m) :
    d.needed roots n ⊆ d.needed roots m :=
  fun _ ⟨x,mem,path⟩ => ⟨x,mem,path.mono le⟩

/-- On an unbounded system the observable requirement is equality at
every finite address. A counterexample still uses only one finite path. -/
theorem all_paths_iff (roots : Set X) (keep : Set K) :
    (∀ x ∈ roots, ∀ path, follow d.original x path = follow (d.restrict keep) x path) ↔
      (⋃ n : ℕ, d.needed roots n) ⊆ keep := by
  rw [Set.iUnion_subset_iff]
  constructor
  · intro same n
    exact (d.preserves_iff roots n keep).mp fun x mem path _ => same x mem path
  · intro live x mem path
    exact (d.preserves_iff roots path.length keep).mpr (live path.length) x mem path
      (Nat.lt_succ_self _)

/-- For a structure exposing the guest moves, the test for each
instruction is a bounded native modality on the original program. -/
theorem native_iff (G : NativeStructure X)
    (moves : ∀ x y, G.step x .any y ↔ step d.original x y)
    (roots : Set X) (n : ℕ) (k : K) :
    k ∈ d.needed roots n ↔ ∃ x ∈ roots,
      G.sat (fun _ => {y | d.changes k y}) (.mayBy .any (.var (0 : Fin 1)) n) x := by
  have edges : (fun x y => G.step x .any y) = step d.original :=
    funext fun x => funext fun y => propext (moves x y)
  simp only [needed,Set.mem_ofPred_eq,NativeStructure.sat_mayBy,edges]
  rfl

end Catalogue
end Mettapedia.GSLT.Control.DecisionSites
