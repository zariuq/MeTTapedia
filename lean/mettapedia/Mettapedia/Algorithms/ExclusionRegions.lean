module

public import Mettapedia.Algorithms.ExclusionSearch

/-!
# Resuming an exclusion search after a change of laws

The search space consists of questions (which premises to omit).
Each checked reason demands a hit. An unresolved question leaves
its supersets unresolved as well. A region can hold many such
questions without enumerating their cross product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.ExclusionSearch

variable {α : Type*}

def Hits (supports : Finset (Finset α)) (cut : Finset α) : Prop :=
  ∀ s ∈ supports, ¬ Disjoint cut s

def Irredundant (supports : Finset (Finset α)) (cut : Finset α) : Prop :=
  Hits supports cut ∧ ∀ t ⊆ cut, Hits supports t → t = cut

variable {b c : Finset (Finset α)} {s t x y : Finset α}

theorem Hits.more (hits : Hits b x) (le : x ⊆ y) : Hits b y :=
  fun _ hs miss => hits _ hs (Disjoint.mono_left le miss)

theorem Hits.fewer (hits : Hits b x) (le : c ⊆ b) : Hits c x :=
  fun _ hs => hits _ (le hs)

variable [DecidableEq α]

def pool (b : Finset (Finset α)) := b.biUnion id

instance (b : Finset (Finset α)) (x : Finset α) : Decidable (Hits b x) := by
  unfold Hits
  infer_instance

def trim (b : Finset (Finset α)) (x : Finset α) : List α → Finset α
  | [] => x
  | i :: is => trim b (if Hits b (x.erase i) then x.erase i else x) is

theorem trim_subset (l : List α) : trim b x l ⊆ x := by
  induction l generalizing x with
  | nil => exact Finset.Subset.refl _
  | cons i is ih =>
    rw [trim]
    split
    · exact Finset.Subset.trans ih (Finset.erase_subset _ _)
    exact ih

theorem Hits.trim_hits (h : Hits b x) (l : List α) : Hits b (trim b x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons i is ih =>
    rw [trim]
    apply ih
    split <;> assumption

theorem essential (l : List α) (small : y ⊆ trim b x l) (hits : Hits b y)
    {i : α} (member : i ∈ trim b x l) (seen : i ∈ l) : i ∈ y := by
  induction l generalizing x with
  | nil => contradiction
  | cons j js ih =>
    rw [trim] at member small
    rcases List.mem_cons.mp seen with rfl | later
    · split at member
      · exact False.elim (Finset.notMem_erase _ _ (trim_subset _ member))
      rename_i cannot
      rw [ite_eq_right cannot] at small
      by_contra miss
      exact cannot (hits.more fun z hz => Finset.mem_erase.mpr
        ⟨by rintro rfl; contradiction, trim_subset _ (small hz)⟩)
    exact ih small member later

theorem Hits.irredundant (h : Hits b x) : Irredundant b (trim b x x.toList) := by
  refine ⟨h.trim_hits _, fun y small valid => Finset.Subset.antisymm small ?_⟩
  intro i hi
  exact essential _ small valid hi (Finset.mem_toList.mpr (trim_subset _ hi))

omit [DecidableEq α] in
theorem fresh (h : Hits b x) (agrees : Disjoint x t) : ¬ ∃ s ∈ b, s ⊆ t :=
  fun ⟨_,hs,le⟩ => h _ hs (Disjoint.mono_right le agrees)

theorem avoids_iff : (¬ ∃ s ∈ b, s ⊆ t) ↔
    ∃ x, Irredundant b x ∧ Disjoint x t := by
  constructor
  · intro novel
    have hits : Hits b (pool b \ t) := by
      intro s hs miss
      apply novel
      refine ⟨s,hs,?_⟩
      intro i hi
      by_contra absent
      exact Finset.disjoint_left.mp miss (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨s,hs,hi⟩,absent⟩) hi
    exact ⟨_, hits.irredundant, Disjoint.mono_left (trim_subset _)
      (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)⟩
  rintro ⟨_,h,disjoint⟩
  exact fresh h.1 disjoint

/-- Each minimal omission has its own separating candidate. A list
of hitting questions covering every novel candidate must include it,
up to names outside the pool. -/
theorem indispensable (small : Irredundant b x) (family : Finset (Finset α))
    (useful : ∀ y ∈ family, Hits b y)
    (account : ∀ t, (¬ ∃ s ∈ b, s ⊆ t) → ∃ y ∈ family, Disjoint y t) :
    ∃ y ∈ family, y ∩ pool b = x := by
  have novel : ¬ ∃ s ∈ b, s ⊆ pool b \ x :=
    fresh small.1 (Finset.disjoint_right.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  obtain ⟨y,mem,sep⟩ := account _ novel
  refine ⟨y,mem,small.2 _ ?_ ?_⟩
  · intro i hi
    obtain ⟨hy,hp⟩ := Finset.mem_inter.mp hi
    by_contra absent
    exact Finset.disjoint_left.mp sep hy (Finset.mem_sdiff.mpr ⟨hp,absent⟩)
  intro s hs
  obtain ⟨i,hy,hi⟩ := Finset.not_disjoint_iff.mp (useful y mem _ hs)
  exact Finset.not_disjoint_iff.mpr ⟨i, Finset.mem_inter.mpr
    ⟨hy,Finset.mem_biUnion.mpr ⟨s,hs,hi⟩⟩,hi⟩

structure Region (α : Type*) where
  yes : Finset α
  no : Finset α
  deriving DecidableEq

namespace Region

variable {r : Region α}

def Contains (r : Region α) (x : Finset α) := r.yes ⊆ x ∧ Disjoint x r.no

instance (r : Region α) (x : Finset α) : Decidable (r.Contains x) := by
  unfold Contains
  infer_instance

def split (r : Region α) : List α → List (Region α)
  | [] => []
  | i :: is =>
    if i ∈ r.no then split r is else
      ⟨insert i r.yes,r.no⟩ :: split ⟨r.yes,insert i r.no⟩ is

/-- Count by occurrence, not just by set membership. No compatible
question is cloned even when several of its members hit this support. -/
theorem partition (l : List α) (x : Finset α) :
    (r.split l).countP (fun c => decide (c.Contains x)) =
      if r.Contains x ∧ ¬ Disjoint x l.toFinset then 1 else 0 := by
  induction l generalizing r with
  | nil => simp [split]
  | cons i is ih =>
    rw [split,List.toFinset_cons]
    split
    · rename_i banned
      rw [ih]
      by_cases yes : r.Contains x
      · have absent : i ∉ x := Finset.disjoint_right.mp yes.2 banned
        simp [Finset.disjoint_insert_right,absent]
      simp [yes]
    rw [List.countP_cons, ih]
    by_cases mem : i ∈ x <;> simp [Contains, Finset.disjoint_insert_right,
      Finset.insert_subset_iff, mem]

theorem cover (h : r.Contains x) (need : ¬ Disjoint x s) :
    ∃ c ∈ r.split s.toList, c.Contains x := by
  by_contra! miss
  have n := partition (r := r) s.toList x
  rw [Finset.toList_toFinset, ite_eq_left ⟨h,need⟩] at n
  have no : (r.split s.toList).countP (fun c => decide (c.Contains x)) = 0 := by
    exact List.countP_eq_zero.mpr fun c hc => by simp [miss c hc]
  exact Nat.zero_ne_one (no.symm.trans n)

end Region

/-- All hitting sets are either residual questions, or covered by
an unresolved question. There is no hidden closure under failure. -/
def Covers (b g : Finset (Finset α)) (todo : List (Region α)) :=
  ∀ x, Hits b x → (∃ h ∈ g, h ⊆ x) ∨ ∃ r ∈ todo, r.Contains x

variable {g : Finset (Finset α)} {todo : List (Region α)} {r : Region α}

omit [DecidableEq α] in
theorem initial : Covers (α := α) ∅ ∅ [⟨∅,∅⟩] :=
  fun x _ => .inr ⟨_,List.mem_cons_self .., by simp [Region.Contains]⟩

theorem Covers.hit (h : Covers b g todo) : Covers (insert s b) g todo :=
  fun x more => h x (more.fewer (Finset.subset_insert _ _))

theorem Covers.branch (h : Covers b g (r::todo)) (hs : s ∈ b) :
    Covers b g (r.split s.toList ++ todo) := by
  intro x hits
  rcases h x hits with gap | ⟨c,hc,member⟩
  · exact .inl gap
  right
  rcases List.mem_cons.mp hc with rfl | later
  · obtain ⟨child,kept,yes⟩ := Region.cover member (hits s hs)
    exact ⟨child,List.mem_append_left _ kept,yes⟩
  exact ⟨c,List.mem_append_right _ later,member⟩

theorem Covers.gap (h : Covers b g (r::todo)) (le : y ⊆ r.yes) :
    Covers b (insert y g) todo := by
  intro x hits
  rcases h x hits with ⟨z,hz,small⟩ | ⟨c,hc,member⟩
  · exact .inl ⟨_, Finset.mem_insert_of_mem hz,small⟩
  rcases List.mem_cons.mp hc with rfl | later
  · exact .inl ⟨_, Finset.mem_insert_self ..,Finset.Subset.trans le member.1⟩
  exact .inr ⟨c,later,member⟩

theorem Covers.prune (h : Covers b g (r::todo)) (mem : y ∈ g) (le : y ⊆ r.yes) :
    Covers b g todo := by
  simpa only [Finset.insert_eq_of_mem mem] using h.gap le

omit [DecidableEq α] in
theorem Covers.enlarge {more : List (Region α)} (h : Covers b g todo)
    (keep : ∀ i ∈ todo, i ∈ more) : Covers b g more := by
  intro x hits
  rcases h x hits with gap | ⟨c,hc,member⟩
  · exact .inl gap
  exact .inr ⟨c,keep _ hc,member⟩

def reopen (todo : List (Region α)) (retry lost : List (Finset α)) :=
  (lost.map fun s => Region.mk ∅ s) ++
  (retry.map fun z => Region.mk z ∅) ++ todo

/-- After an arbitrary revision, previously unresolved exclusions
are live again. The only other regions to reconsider consist of
questions disjoint from a lost reason. No monotonicity of the laws,
or knowledge of the answers to new questions, is assumed. -/
theorem Covers.revise (h : Covers b g todo) {now : Finset (Finset α)}
    {retry removed : List (Finset α)} (again : ∀ i ∈ g, i ∈ retry)
    (drop : ∀ i ∈ b, i ∉ now → i ∈ removed) :
    Covers now ∅ (reopen todo retry removed) := by
  intro x hits
  right
  by_cases old : Hits b x
  · rcases h x old with ⟨z,hz,small⟩ | ⟨c,hc,member⟩
    · refine ⟨⟨z,∅⟩,List.mem_append_left _ (List.mem_append_right _ ?_),small, by simp⟩
      exact List.mem_map.mpr ⟨z,again _ hz,rfl⟩
    exact ⟨c,List.mem_append_right _ hc,member⟩
  unfold Hits at old
  push Not at old
  obtain ⟨s,hs,miss⟩ := old
  have lost := drop s hs (fun kept => hits s kept miss)
  refine ⟨⟨∅,s⟩,List.mem_append_left _ (List.mem_append_left _ ?_),Finset.empty_subset _,miss⟩
  exact List.mem_map.mpr ⟨s,lost,rfl⟩

/-- A finished queue need not mean all explanations are known. -/
theorem Covers.done (h : Covers b g []) (novel : ¬ ∃ s ∈ b, s ⊆ t) :
    ∃ z ∈ g, Disjoint z t := by
  obtain ⟨x,minimal,sep⟩ := avoids_iff.mp novel
  rcases h x minimal.1 with ⟨z,hz,le⟩ | ⟨_,bad,_⟩
  · exact ⟨z,hz,Disjoint.mono_left le sep⟩
  contradiction

namespace Region

theorem width (r : Region α) (l : List α) : (r.split l).length ≤ l.length := by
  induction l generalizing r with
  | nil => simp [split]
  | cons i is ih =>
    rw [split,List.length_cons]
    split
    · exact Nat.le_succ_of_le (ih _)
    rw [List.length_cons]
    exact Nat.succ_le_succ (ih _)

theorem member {c r : Region α} {l : List α} (child : c ∈ r.split l) :
    r.yes ⊆ c.yes ∧ ¬ Disjoint c.yes l.toFinset := by
  induction l generalizing r with
  | nil => simp [split] at child
  | cons i is ih =>
    have extend {a : Region α} (same : a.yes = r.yes) (inTail : c ∈ a.split is) :
        r.yes ⊆ c.yes ∧ ¬ Disjoint c.yes (i::is).toFinset := by
      obtain ⟨le,miss⟩ := ih inTail
      rw [same] at le
      exact ⟨le, fun h => miss (Disjoint.mono_right (by simp) h)⟩
    rw [split] at child
    split at child
    · exact extend rfl child
    rcases List.mem_cons.mp child with rfl | tail
    · exact ⟨Finset.subset_insert ..,
        Finset.not_disjoint_iff.mpr ⟨i,Finset.mem_insert_self ..,by simp⟩⟩
    exact extend (a := ⟨r.yes,insert i r.no⟩) rfl tail

def missed (b : Finset (Finset α)) (r : Region α) := b.filter (Disjoint r.yes)

theorem descends (inBook : s ∈ b) (missing : Disjoint r.yes s)
    {c : Region α} (child : c ∈ r.split s.toList) :
    (c.missed b).card < (r.missed b).card := by
  obtain ⟨more,hit⟩ := member child
  rw [Finset.toList_toFinset] at hit
  apply Finset.card_lt_card
  refine ⟨fun i hi => ?_,fun le => hit ?_⟩
  · obtain ⟨seen,dis⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨seen, Disjoint.mono_left more dis⟩
  exact (Finset.mem_filter.mp (le (Finset.mem_filter.mpr ⟨inBook,missing⟩))).2

end Region

/-- Each pending region has room for the siblings that descending
through its remaining supports could place on the stack. -/
def Fits (b : Finset (Finset α)) (d limit : Nat) : List (Region α) → Prop
  | [] => True
  | a::as => as.length + d * (a.missed b).card < limit ∧ Fits b d limit as

variable {d n : Nat}

theorem Fits.size (h : Fits b d n todo) : todo.length ≤ n := by
  cases todo with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    rw [Fits] at h
    rw [List.length_cons]
    omega

theorem fits (xs : List (Region α)) (bound : xs.length + d * b.card ≤ n) : Fits b d n xs := by
  induction xs with
  | nil => simp [Fits]
  | cons a tail ih =>
    rw [List.length_cons] at bound
    have le := Nat.mul_le_mul_left d (Finset.card_le_card
      (show a.missed b ⊆ b from Finset.filter_subset _ _))
    exact ⟨by omega, ih (by omega)⟩

theorem Fits.drop (h : Fits b d n (r::todo)) : Fits b d n todo := h.2

theorem Fits.split (h : Fits b d n (r::todo)) (inBook : s ∈ b)
    (missing : Disjoint r.yes s) (width : s.card ≤ d+1) :
    Fits b d n (r.split s.toList ++ todo) := by
  have room := h.1
  have top : (r.split s.toList).length ≤ d+1 :=
    (r.width _).trans (by simpa using width)
  suffices ∀ xs : List (Region α), xs.length ≤ d+1 →
      (∀ a ∈ xs, (a.missed b).card < (r.missed b).card) → Fits b d n (xs ++ todo) from
    this _ top fun _ child => Region.descends inBook missing child
  intro xs
  induction xs with
  | nil => exact fun _ _ => h.2
  | cons a tail ih =>
    intro len below
    rw [List.length_cons] at len
    rw [List.cons_append,Fits,List.length_append]
    have le := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (below a List.mem_cons_self))
    rw [Nat.mul_succ] at le
    exact ⟨by omega, ih (by omega) fun x hx => below x (List.mem_cons_of_mem _ hx)⟩

theorem Fits.learn (h : Fits b d n todo) : Fits (insert s b) d (n+d) todo := by
  induction todo with
  | nil => simp [Fits]
  | cons a tail ih =>
    have inc : a.missed (insert s b) ⊆ insert s (a.missed b) := by
      intro i hi
      obtain ⟨mem, dis⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_insert.mp mem with rfl | old
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨old,dis⟩)
    have le := Nat.mul_le_mul_left d
      ((Finset.card_le_card inc).trans (Finset.card_insert_le _ _))
    rw [Nat.mul_succ] at le
    have := h.1
    exact ⟨by omega,ih h.2⟩

/-- A run between revisions. The seed can itself be the result of
reopening an older search. A gap counts as an attempt, not a proof of
impossibility. There is no assumption that the proof finder is complete. -/
inductive Exploration (ok : Finset α → Prop) (d : Nat)
    (start : Finset (Finset α)) (seed : List (Region α)) :
    Finset (Finset α) → Finset (Finset α) → List (Region α) → Prop
  | begin : Exploration ok d start seed start ∅ seed
  | split {b g r rest s} :
      Exploration ok d start seed b g (r::rest) →
      s ∈ b → Disjoint r.yes s → s.card ≤ d+1 →
      Exploration ok d start seed b g (r.split s.toList ++ rest)
  | prune {b g r rest x} :
      Exploration ok d start seed b g (r::rest) → x ∈ g → x ⊆ r.yes →
      Exploration ok d start seed b g rest
  | learn {b g r rest s} :
      Exploration ok d start seed b g (r::rest) →
      Hits b r.yes → (∀ z ∈ g, ¬ z ⊆ r.yes) →
      Disjoint (trim b r.yes r.yes.toList) s → ok s →
      Exploration ok d start seed (insert s b) g (r::rest)
  | gap {b g r rest} :
      Exploration ok d start seed b g (r::rest) →
      Hits b r.yes → (∀ z ∈ g, ¬ z ⊆ r.yes) →
      Exploration ok d start seed b (insert (trim b r.yes r.yes.toList) g) rest

variable {ok : Finset α → Prop} {seed : List (Region α)} {start : Finset (Finset α)}

theorem Exploration.covers (run : Exploration ok d start seed b g todo)
    (initially : Covers start ∅ seed) : Covers b g todo := by
  induction run with
  | begin => exact initially
  | split _ hs _ _ ih => exact ih.branch hs
  | prune _ hz le ih => exact ih.prune hz le
  | learn _ _ _ _ _ ih => exact ih.hit
  | gap _ _ _ ih => exact ih.gap (trim_subset _)

theorem Exploration.room (run : Exploration ok d start seed b g todo) :
    Fits b d (seed.length + d * b.card) todo := by
  induction run with
  | begin => exact fits _ le_rfl
  | split _ hs miss w ih => exact ih.split hs miss w
  | prune _ _ _ ih => exact ih.drop
  | @learn b g r rest s _ hits _ free _ ih =>
    have new : s ∉ b := fun hs => hits.irredundant.1 _ hs free
    rw [Finset.card_insert_of_notMem new, Nat.mul_succ, ← Nat.add_assoc]
    exact ih.learn
  | gap _ _ _ ih => exact ih.drop

theorem Exploration.space (run : Exploration ok d start seed b g todo) :
    todo.length ≤ seed.length + d * b.card :=
  run.room.size

/-- The only hit of an edge cannot be dropped. -/
def forced (b : Finset (Finset α)) (x : Finset α) :=
  x.filter fun i => ∃ s ∈ b, s ∩ x = {i}

theorem forced_subset (valid : Hits b y) (le : y ⊆ x) : forced b x ⊆ y := by
  intro i hi
  obtain ⟨_,s,hs,only⟩ := Finset.mem_filter.mp hi
  obtain ⟨j,hj,inS⟩ := Finset.not_disjoint_iff.mp (valid s hs)
  have same : j ∈ s ∩ x := Finset.mem_inter.mpr ⟨inS,le hj⟩
  rw [only,Finset.mem_singleton] at same
  rwa [← same]

/-- A sufficient set of forced names makes the order of the
deletion pass immaterial. -/
theorem forced_trim (binds : Hits b x) (enough : Hits b (forced b x))
    (ySmall : Irredundant b y) (sub : y ⊆ x) :
    forced b x = y ∧ y = trim b x x.toList := by
  have eq := ySmall.2 _ (forced_subset ySmall.1 sub) enough
  exact ⟨eq,eq.symm.trans (binds.irredundant.2 _ (forced_subset binds.irredundant.1
    (trim_subset _)) enough)⟩

theorem Exploration.sound (run : Exploration ok d start seed b g todo)
    (accepted : ∀ s ∈ start, ok s) : ∀ s ∈ b, ok s := by
  induction run with
  | begin => exact accepted
  | split _ _ _ _ ih | prune _ _ _ ih | gap _ _ _ ih => exact ih
  | learn _ _ _ _ valid ih =>
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | old
    · exact valid
    exact ih i old

/-- At completion every missing minimal support has a specific
unresolved omission compatible with it. -/
theorem Exploration.accounted (run : Exploration ok d start seed b g [])
    (accepted : ∀ s ∈ start, ok s) (initially : Covers start ∅ seed)
    (small : ∀ y, ok y → y ⊆ t → y = t) :
    t ∈ b ∨ ∃ z ∈ g, Disjoint z t := by
  by_cases seen : t ∈ b
  · exact .inl seen
  right
  apply (run.covers initially).done
  rintro ⟨y,mem,sub⟩
  exact seen ((small _ (run.sound accepted _ mem) sub) ▸ mem)

theorem Irredundant.within (small : Irredundant b x) : x ⊆ pool b := by
  have hits : Hits b (x ∩ pool b) := by
    intro s hs
    obtain ⟨i,hx,hi⟩ := Finset.not_disjoint_iff.mp (small.1 s hs)
    exact Finset.not_disjoint_iff.mpr ⟨i, Finset.mem_inter.mpr
      ⟨hx,Finset.mem_biUnion.mpr ⟨s,hs,hi⟩⟩,hi⟩
  exact Finset.inter_eq_left.mp (small.2 _ Finset.inter_subset_left hits)

def unasked (p : Finset α) (b g : Finset (Finset α)) :=
  p.powerset.filter fun x => Hits b x ∧ ∀ z ∈ g, ¬ z ⊆ x

theorem due {p : Finset α} (enough : pool b ⊆ p)
    (ask : Hits b x) (live : ∀ z ∈ g, ¬ z ⊆ x) :
    trim b x x.toList ∈ unasked p b g :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.trans ask.irredundant.within enough),
    ask.irredundant.1,fun z hz le => live z hz (Finset.Subset.trans le (trim_subset _))⟩

theorem Exploration.budget (run : Exploration ok d start seed b g todo)
    {p : Finset α} (enough : pool b ⊆ p) :
    b.card + g.card + (unasked p b g).card ≤ start.card + 2 ^ p.card := by
  induction run with
  | begin =>
    have le := Finset.card_le_card (show unasked p start ∅ ⊆ p.powerset from
      Finset.filter_subset _ _)
    rw [Finset.card_powerset] at le
    simpa using Nat.add_le_add_left le start.card
  | split _ _ _ _ ih | prune _ _ _ ih => exact ih enough
  | @learn b g r rest s _ ask live sep _ ih =>
    have old : pool b ⊆ p := by
      intro i hi
      obtain ⟨a,ha,seen⟩ := Finset.mem_biUnion.mp hi
      exact enough (Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem ha,seen⟩)
    have less : unasked p (insert s b) g ⊂ unasked p b g := by
      refine ⟨?_,fun le => ?_⟩
      · intro x hx
        obtain ⟨sub,hit,free⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨sub,hit.fewer (Finset.subset_insert ..),free⟩
      exact (Finset.mem_filter.mp (le (due old ask live))).2.1 s (Finset.mem_insert_self ..) sep
    have := Finset.card_lt_card less
    have oldBound := ih old
    have num := Finset.card_insert_le s b
    omega
  | @gap b g r rest _ ask live ih =>
    let z := trim b r.yes r.yes.toList
    have less : unasked p b (insert z g) ⊂ unasked p b g := by
      refine ⟨?_,fun le => ?_⟩
      · intro x hx
        obtain ⟨sub,hit,free⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨sub,hit,fun _ hz => free _ (Finset.mem_insert_of_mem hz)⟩
      exact (Finset.mem_filter.mp (le (due enough ask live))).2.2 z (Finset.mem_insert_self ..)
        (Finset.Subset.refl _)
    change b.card + (insert z g).card + (unasked p b (insert z g)).card ≤ _
    have := Finset.card_lt_card less
    have oldBound := ih enough
    have num := Finset.card_insert_le z g
    omega

/-- Every call adds either one new support or one new gap. Even
names belonging only to an earlier revision are not needed in
the bound: trimming removes them before the call. -/
theorem Exploration.cost (run : Exploration ok d start seed b g todo) :
    b.card + g.card - start.card ≤ 2 ^ (pool b).card := by
  have bound := run.budget (p := pool b) (Finset.Subset.refl _)
  rw [Nat.sub_le_iff_le_add, Nat.add_comm _ start.card]
  exact (Nat.le_add_right _ _).trans bound

theorem new_gap (live : ∀ z ∈ g, ¬ z ⊆ x) :
    trim b x x.toList ∉ g :=
  fun seen => live _ seen (trim_subset _)

theorem new_support (ask : Hits b x) (sep : Disjoint (trim b x x.toList) s) :
    s ∉ b :=
  fun seen => ask.irredundant.1 _ seen sep

end Mettapedia.Algorithms.ExclusionSearch
