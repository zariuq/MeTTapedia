module

public import Mettapedia.OSLF.Syntax.FieldPath
public import Mathlib.Data.Finset.Card

/-!
# Learning exclusions from intermediate states

The producer chooses one candidate at a time. A receiver can refuse it at
one of its states. Learning the key of that state removes whole families
of candidates. The candidate itself, not a key for it, is what is returned.
All negative results below concern the supplied space of candidates.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.PathExclusions

universe u v w
variable {D : Type u} {V : Type v} {K : Type w}

inductive Reply (D : Type u) where
  | found (d : D)
  | exhausted
  | pending

variable (visit : D → List V) (key : V → K) (allowed : V → Bool)

def Admitted (d : D) : Prop := ∀ x ∈ visit d, allowed x = true

def Avoids (omitKeys : Finset K) (d : D) : Prop :=
  ∀ x ∈ visit d, key x ∉ omitKeys

/-- A producer may give up. It may report exhaustion only when no
candidate avoids the exclusions. It need not order the family in
any particular way, or know anything about the receiver. -/
structure Reliable (offer : Finset K → Reply D) : Prop where
  fresh : ∀ {ks d}, offer ks = .found d → Avoids visit key ks d
  closed : ∀ {ks}, offer ks = .exhausted → ∀ d, ¬ Avoids visit key ks d

/-- No acceptable vertex shares a key with a forbidden one. -/
def Respects : Prop := ∀ x y, key x = key y → allowed x = allowed y

def Clean (ks : Finset K) : Prop := ∀ x, key x ∈ ks → allowed x = false

theorem survives {ks : Finset K} (clean : Clean key allowed ks) {d : D}
    (good : Admitted visit allowed d) : Avoids visit key ks d := by
  intro x mem bad
  exact Bool.false_ne_true ((clean x bad).symm.trans (good x mem))

variable [DecidableEq K]

theorem learn {ks : Finset K} (safe : Respects key allowed)
    (clean : Clean key allowed ks) {x : V} (bad : allowed x = false) :
    Clean key allowed (insert (key x) ks) := by
  intro y h
  rcases Finset.mem_insert.mp h with same | old
  · exact (safe y x same).trans bad
  · exact clean y old

variable (offer : Finset K → Reply D)

/-- Search fuel counts calls to the producer, not internal proof steps. -/
def seek : Nat → Finset K → Reply D
  | 0, _ => .pending
  | fuel + 1, ks =>
    match offer ks with
    | .found d =>
      match (visit d).find? (fun x => !(allowed x)) with
      | none => .found d
      | some x => seek fuel (insert (key x) ks)
    | other => other

theorem seek_sound {fuel : Nat} {ks : Finset K} {d : D}
    (hit : seek visit key allowed offer fuel ks = .found d) : Admitted visit allowed d := by
  induction fuel generalizing ks with
  | zero => cases hit
  | succ fuel ih =>
    rw [seek] at hit
    split at hit
    · split at hit
      · cases hit
        rename_i miss
        simpa [Admitted] using List.find?_eq_none.mp miss
      · exact ih hit
    · rename_i cannot
      exact (cannot d hit).elim

theorem seek_exhausted (safe : Respects key allowed) (law : Reliable visit key offer)
    {fuel : Nat} {ks : Finset K} (clean : Clean key allowed ks)
    (miss : seek visit key allowed offer fuel ks = .exhausted) :
    ∀ d, ¬ Admitted visit allowed d := by
  induction fuel generalizing ks with
  | zero => cases miss
  | succ fuel ih =>
    rw [seek] at miss
    cases e : offer ks with
    | pending => simp [e] at miss
    | exhausted => exact fun d h => law.closed e d (survives visit key allowed clean h)
    | found a =>
      rw [e] at miss
      cases h : (visit a).find? (fun x => !(allowed x)) with
      | none => simp [h] at miss
      | some x =>
        have bad : allowed x = false := by simpa using List.find?_some h
        exact ih (learn key allowed safe clean bad) (by simpa only [h] using miss)

/-- A finite cover of failing keys, not a bound on the number, length
or branching degree of the paths. It suffices to cover states actually
visited. -/
def Covers (bad : Finset K) :=
  ∀ d x, x ∈ visit d → allowed x = false → key x ∈ bad

theorem settles (law : Reliable visit key offer) (total : ∀ ks, offer ks ≠ .pending)
    {bad : Finset K} (cover : Covers visit key allowed bad)
    {fuel : Nat} {ks : Finset K} (sub : ks ⊆ bad) (room : bad.card < fuel + ks.card) :
    seek visit key allowed offer fuel ks ≠ .pending := by
  induction fuel generalizing ks with
  | zero => have := Finset.card_le_card sub; omega
  | succ fuel ih =>
    rw [seek]
    cases e : offer ks with
    | pending => exact (total ks e).elim
    | exhausted => simp
    | found d =>
      cases h : (visit d).find? (fun x => !(allowed x)) with
      | none => simp [h]
      | some x =>
        have mem := List.mem_of_find?_eq_some h
        have fresh := law.fresh e x mem
        have badx := cover d x mem (by simpa using List.find?_some h)
        have next : insert (key x) ks ⊆ bad := Finset.insert_subset badx sub
        simpa only [h] using ih next (by rw [Finset.card_insert_of_notMem fresh]; omega)

theorem attainable_iff (safe : Respects key allowed) (law : Reliable visit key offer)
    (total : ∀ ks, offer ks ≠ .pending)
    {bad : Finset K} (cover : Covers visit key allowed bad) :
    (∃ d, seek visit key allowed offer (bad.card + 1) ∅ = .found d) ↔
      ∃ d, Admitted visit allowed d := by
  constructor
  · exact fun ⟨d, hit⟩ => ⟨d, seek_sound visit key allowed offer hit⟩
  · rintro ⟨d, ok⟩
    cases t : seek visit key allowed offer (bad.card + 1) ∅ with
    | found a => exact ⟨a, rfl⟩
    | pending =>
      exact (settles visit key allowed offer law total cover (Finset.empty_subset _)
        (by simp : bad.card < bad.card + 1 + (∅ : Finset K).card) t).elim
    | exhausted =>
      exact (seek_exhausted visit key allowed offer safe law (by simp [Clean]) t d ok).elim

/-- An executable producer on an explicit list of alternatives. Absence
of an uncovered list element is not exhaustion in a larger space. -/
def scan (xs : List D) (ks : Finset K) : Reply D :=
  match xs.find? (fun d => (visit d).all fun x => decide (key x ∉ ks)) with
  | none => .exhausted
  | some d => .found d

theorem scan_reliable (xs : List D) (all : ∀ d, d ∈ xs) :
    Reliable visit key (scan visit key xs) := by
  constructor
  · intro ks d hit
    unfold scan at hit
    split at hit
    · contradiction
    · cases hit
      rename_i eq
      simpa [Avoids, List.all_eq_true] using List.find?_some eq
  · intro ks stop d avoid
    unfold scan at stop
    split at stop
    · rename_i eq
      exact List.find?_eq_none.mp eq d (all d) (by simpa [List.all_eq_true, Avoids] using avoid)
    · contradiction

theorem pair_test {x y : V} (bad : allowed x = false) (good : allowed y = true) :
    let visit : Bool → List V := fun b => [if b then y else x]
    seek visit key allowed (scan visit key [false, true]) 2 ∅ =
      if key y = key x then .exhausted else .found true := by
  by_cases same : key y = key x <;> simp [same, seek, scan, bad, good]

/-- Every mixed key has a two-candidate counterexample. -/
theorem respects_iff :
    Respects key allowed ↔
      ∀ x y, allowed x = false → allowed y = true →
        let visit : Bool → List V := fun b => [if b then y else x]
        seek visit key allowed (scan visit key [false, true]) 2 ∅ = .found true := by
  constructor
  · intro h x y bad good
    have ne : key y ≠ key x := by
      intro same
      exact Bool.false_ne_true (bad.symm.trans ((h x y same.symm).trans good))
    exact (pair_test key allowed bad good).trans (ite_eq_right ne)
  · intro works x y e
    cases a : allowed x <;> cases b : allowed y
    · rfl
    · have h := works x y a b
      dsimp only at h
      rw [pair_test key allowed a b, ite_eq_left e.symm] at h
      contradiction
    · have h := works y x b a
      dsimp only at h
      rw [pair_test key allowed b a, ite_eq_left e] at h
      contradiction
    · rfl

/-- Retest representative vertices, not a purported cache of decisions.
An unfinished retest does not entitle the new observer to a cut. -/
def retain (test : V → Option Bool) (history : List V) : Finset K :=
  ((history.filter fun x => test x == some false).map key).toFinset

theorem retain_iff (test : V → Option Bool) (history : List V) (k : K) :
    k ∈ retain key test history ↔ ∃ x ∈ history, test x = some false ∧ key x = k := by
  simp [retain, and_assoc]

theorem retain_clean (safe : Respects key allowed)
    (test : V → Option Bool) (sound : ∀ x, test x = some false → allowed x = false)
    (history : List V) : Clean key allowed (retain key test history) := by
  intro x mem
  obtain ⟨y, _, h, e⟩ := (retain_iff key test history _).mp mem
  exact (safe x y e.symm).trans (sound y h)

/-- With decisive retesting this is the greatest safe subset of the
old keys. The new reader need not be a refinement of the old one. -/
theorem greatest (safe : Respects key allowed) (history : List V) (ks : Finset K) :
    ks ⊆ retain key (some ∘ allowed) history ↔
      ks ⊆ (history.map key).toFinset ∧ Clean key allowed ks := by
  constructor
  · intro sub
    constructor
    · intro k mem
      obtain ⟨x, hit, _, eq⟩ := (retain_iff key _ _ _).mp (sub mem)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hit, eq⟩)
    · exact fun x mem =>
        retain_clean key allowed safe _ (fun _ h => Option.some.inj h) history x (sub mem)
  · rintro ⟨sub, clean⟩ k mem
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub mem))
    exact (retain_iff key _ _ _).mpr ⟨x, hit, congrArg some (clean x mem), rfl⟩

theorem settles_after_revision (law : Reliable visit key offer) (total : ∀ ks, offer ks ≠ .pending)
    {bad : Finset K} (cover : Covers visit key allowed bad) (ks : Finset K) :
    seek visit key allowed offer ((bad \ ks).card + 1) ks ≠ .pending := by
  have large : Covers visit key allowed (bad ∪ ks) :=
    fun d x mem fail => Finset.mem_union.mpr (Or.inl (cover d x mem fail))
  apply settles visit key allowed offer law total large (Finset.subset_union_right)
  have size := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := bad) (s₂ := ks))
  have eq : (bad ∪ ks) \ ks = bad \ ks := by ext; simp
  rw [eq] at size
  omega

open CompatibleDerivations FieldScopes

variable {S : Signature} {Γ : Ctx S} {s : S.Srt} {R : RootFamily.{u} S}
  {t v : Term S Γ s}

def vertices : {t v : Term S Γ s} → Path R t v → List (Term S Γ s)
  | t, _, .refl _ => [t]
  | t, _, .cons _ rest => t :: vertices rest

theorem path_iff (P : Policy S) (p : Access Γ) (d : Path R t v) :
    Admitted vertices (check P p) d ↔ Footprint.admitted P p d := by
  induction d with
  | refl => simp [Admitted, vertices, Footprint.admitted]
  | cons _ _ ih => simp [Admitted, vertices, Footprint.admitted, ← ih]

omit [DecidableEq K] in
/-- A single state key can be used at every revision exactly when it
retains the set of fields crossed by a free read. -/
theorem key_iff (label : Term S Γ s → K) :
    (∀ P : Policy S, Respects label (check P full)) ↔
      ∀ a b, label a = label b → ∀ k,
        k ∈ (Footprint.collect a).ports ↔ k ∈ (Footprint.collect b).ports := by
  constructor
  · intro h a b eq
    exact (Footprint.observable_iff a b).mp fun P => h P a b eq
  · intro h P a b eq
    exact (Footprint.observable_iff a b).mpr (h a b eq) P

theorem find_path_iff (P : Policy S) (p : Access Γ) (label : Term S Γ s → K)
    (produce : Finset K → Reply (Path R t v)) (safe : Respects label (check P p))
    (law : Reliable vertices label produce)
    (total : ∀ ks, produce ks ≠ .pending)
    {bad : Finset K} (cover : Covers (vertices (t := t) (v := v) (R := R)) label (check P p) bad) :
    (∃ d, seek vertices label (check P p) produce (bad.card + 1) ∅ = .found d) ↔
      ∃ d : Path R t v, Footprint.admitted P p d := by
  rw [attainable_iff vertices label (check P p) produce safe law total cover]
  exact exists_congr fun d => path_iff P p d

end Mettapedia.OSLF.Binding.PathExclusions
