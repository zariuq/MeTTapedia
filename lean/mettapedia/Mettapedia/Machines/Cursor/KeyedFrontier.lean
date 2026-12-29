module

public import Mathlib.Data.List.Basic

/-!
# Maintaining an antichain when a comparison has a necessary key

An element with a key can be covered only at that key. An unkeyed
element can be covered anywhere. Distinct present keys therefore
separate two groups in both directions. This is weaker than partitioning
the order into independent components. The final unkeyed group may
need every earlier component.

The frontier contains actual inputs. Its order is immaterial to this
observation, which asks for a covering witness and never which one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.KeyedFrontier

variable {A K : Type}

structure Order (A K : Type) where
  key : A → Option K
  covers : A → A → Bool
  refl : ∀ a, covers a a
  trans : ∀ {a b c}, covers a b → covers b c → covers a c
  locate : ∀ {a b i}, covers a b → key b = some i → key a = some i

namespace Order

variable (o : Order A K)

/-- Every returned row was offered and every offered row has a witness. -/
structure Reduces (offered kept : List A) : Prop where
  subset : kept ⊆ offered
  total : ∀ a ∈ offered, ∃ b ∈ kept, o.covers b a = true

variable {xs ys zs : List A} {a b : A}

theorem unchanged (xs : List A) : o.Reduces xs xs :=
  ⟨fun _ h => h, fun a ha => ⟨a, ha, o.refl a⟩⟩

variable {o}

theorem Reduces.thenKeep (h : o.Reduces xs ys) (g : o.Reduces ys zs) : o.Reduces xs zs := by
  refine ⟨fun _ ha => h.subset (g.subset ha), ?_⟩
  intro a ha
  obtain ⟨b, hb, ba⟩ := h.total a ha
  obtain ⟨c, hc, cb⟩ := g.total b hb
  exact ⟨c, hc, o.trans cb ba⟩

theorem Reduces.append {us vs : List A} (h : o.Reduces xs ys) (g : o.Reduces us vs) :
    o.Reduces (xs ++ us) (ys ++ vs) := by
  constructor
  · intro a ha
    exact List.mem_append.mpr ((List.mem_append.mp ha).imp (fun m => h.subset m) (fun m => g.subset m))
  · intro a ha
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨b, hb, ba⟩ := h.total a m
      exact ⟨b, List.mem_append_left _ hb, ba⟩
    · obtain ⟨b, hb, ba⟩ := g.total a m
      exact ⟨b, List.mem_append_right _ hb, ba⟩

/-- Keeping either storage order gives the same observation. -/
theorem Reduces.reorder (h : o.Reduces xs ys) (perm : ys.Perm zs) : o.Reduces xs zs := by
  refine ⟨fun _ ha => h.subset (perm.mem_iff.mpr ha), ?_⟩
  intro a ha
  obtain ⟨b, hb, ba⟩ := h.total a ha
  exact ⟨b, perm.mem_iff.mp hb, ba⟩

variable (o)

def Apart (a b : A) : Prop := ¬ o.covers a b ∧ ¬ o.covers b a

/-- Insertion against the active group, in any order. If a candidate
is beaten after displacing others, its witness covers those too. -/
def put (a : A) : List A → List A
  | [] => [a]
  | b :: rest =>
    if o.covers b a then b :: rest
    else if o.covers a b then put a rest else b :: put a rest

theorem put_reduces (a : A) (xs : List A) : o.Reduces (a :: xs) (o.put a xs) := by
  induction xs with
  | nil => exact o.unchanged [a]
  | cons b rest ih =>
    rw [put]
    split
    · rename_i ba
      refine ⟨fun _ h => List.mem_cons_of_mem _ h, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact ⟨b, List.mem_cons_self, ba⟩
      · exact ⟨c, h, o.refl _⟩
    · split
      · rename_i ab
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp (ih.subset hc) with rfl|h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|h
          · exact ih.total _ List.mem_cons_self
          rcases List.mem_cons.mp h with rfl|h
          · obtain ⟨d, hd, da⟩ := ih.total _ List.mem_cons_self
            exact ⟨d, hd, o.trans da ab⟩
          · exact ih.total _ (List.mem_cons_of_mem _ h)
      · have kept := (o.unchanged [b]).append ih
        constructor
        · intro c hc
          exact (List.Perm.swap _ _ _).mem_iff.mp (kept.subset hc)
        · intro c hc
          exact kept.total c ((List.Perm.swap _ _ _).mem_iff.mpr hc)

theorem put_apart (a : A) (h : xs.Pairwise o.Apart) : (o.put a xs).Pairwise o.Apart := by
  induction xs with
  | nil => simp [put]
  | cons b rest ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp h
    rw [put]
    split
    · exact h
    · rename_i ba
      split
      · exact ih later
      · rename_i ab
        refine List.pairwise_cons.mpr ⟨?_, ih later⟩
        intro c hc
        rcases List.mem_cons.mp ((o.put_reduces a rest).subset hc) with rfl|mem
        · exact ⟨ba, ab⟩
        · exact first c mem

theorem apart_keys {i j : K} (ha : o.key a = some i) (hb : o.key b = some j)
    (diff : i ≠ j) : o.Apart a b :=
  ⟨fun h => diff (Option.some.inj (ha.symm.trans (o.locate h hb))),
   fun h => diff (Option.some.inj ((o.locate h ha).symm.trans hb))⟩

theorem skip (a : A) (past rest : List A) (independent : ∀ b ∈ past, o.Apart b a) :
    o.put a (past ++ rest) = past ++ o.put a rest := by
  induction past with
  | nil => rfl
  | cons b earlier ih =>
    have here := independent b List.mem_cons_self
    have more := ih fun c hc => independent c (List.mem_cons_of_mem _ hc)
    simp only [List.cons_append, put, ite_eq_right here.1, ite_eq_right here.2, more]

theorem skip_keys {i : K} (ha : o.key a = some i)
    (outside : ∀ b ∈ xs, ∃ j, o.key b = some j ∧ j ≠ i) (rest : List A) :
    o.put a (xs ++ rest) = xs ++ o.put a rest := by
  apply o.skip
  intro b hb
  obtain ⟨_, k, diff⟩ := outside b hb
  exact o.apart_keys k ha diff

def reduce (xs : List A) : List A := xs.foldr o.put []

theorem reduce_reduces (xs : List A) : o.Reduces xs (o.reduce xs) := by
  induction xs with
  | nil => exact o.unchanged []
  | cons a xs ih => exact ((o.unchanged [a]).append ih).thenKeep (o.put_reduces a _)

theorem reduce_apart (xs : List A) : (o.reduce xs).Pairwise o.Apart := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact o.put_apart a ih

variable [DecidableEq K]

/-- The bucket is an order-preserving subsequence. -/
def bucket (a : A) (xs : List A) : List A :=
  match o.key a with
  | none => xs
  | some i => xs.filter fun b => decide (o.key b = some i)

theorem lookup (a : A) (xs : List A) :
    (o.bucket a xs).any (fun b => o.covers b a) ↔ ∃ b ∈ xs, o.covers b a = true := by
  rw [List.any_eq_true]
  unfold bucket
  split
  · rfl
  · rename_i i h
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨b, hb, ba⟩ => ⟨b, hb.1, ba⟩,
      fun ⟨b, hb, ba⟩ => ⟨b, ⟨hb, o.locate ba h⟩, ba⟩⟩


/-- If the storage order groups equal keys together, the chosen bucket
is exactly the contiguous run. Its neighbours do not need comparisons. -/
theorem run_eq {i : K} (ha : o.key a = some i) (past group later : List A)
    (left : ∀ b ∈ past, o.key b ≠ some i)
    (inside : ∀ b ∈ group, o.key b = some i)
    (right : ∀ b ∈ later, o.key b ≠ some i) :
    o.bucket a (past ++ group ++ later) = group := by
  have none (l : List A) (outside : ∀ b ∈ l, o.key b ≠ some i) :
      l.filter (fun b => decide (o.key b = some i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨hb, eq⟩ := List.mem_filter.mp hb
    exact outside b hb (of_decide_eq_true eq)
  have pick : group.filter (fun b => decide (o.key b = some i)) = group :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (inside b hb)
  simp only [bucket, ha, List.filter_append, none past left, none later right, pick,
    List.nil_append, List.append_nil]

theorem run_lookup {i : K} (ha : o.key a = some i) (past group later : List A)
    (left : ∀ b ∈ past, o.key b ≠ some i)
    (inside : ∀ b ∈ group, o.key b = some i)
    (right : ∀ b ∈ later, o.key b ≠ some i) :
    group.any (fun b => o.covers b a) ↔ ∃ b ∈ past ++ group ++ later, o.covers b a = true := by
  rw [← o.lookup, o.run_eq ha past group later left inside right]

/-- Admission is an observation of the two frontiers alone. -/
def below (xs ys : List A) : Bool :=
  xs.all fun a => (o.bucket a ys).any fun b => o.covers b a

variable {o}

theorem Reduces.compare {us vs : List A} (h : o.Reduces xs ys) (g : o.Reduces us vs) :
    o.below ys vs ↔ ∀ a ∈ xs, ∃ b ∈ us, o.covers b a = true := by
  simp only [below, List.all_eq_true, lookup]
  constructor
  · intro ok a ha
    obtain ⟨a', keep, aa⟩ := h.total a ha
    obtain ⟨b, hb, ba⟩ := ok a' keep
    exact ⟨b, g.subset hb, o.trans ba aa⟩
  · intro ok a ha
    obtain ⟨b, hb, ba⟩ := ok a (h.subset ha)
    obtain ⟨c, hc, cb⟩ := g.total b hb
    exact ⟨c, hc, o.trans cb ba⟩

end Order

end Mettapedia.Machines.Cursor.KeyedFrontier
