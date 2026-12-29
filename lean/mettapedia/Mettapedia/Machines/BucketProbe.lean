module

public import Mettapedia.Machines.BoundedProbeTable

/-!
# Bounded probing with overflow marks and in-bucket deletion

A key has a finite itinerary of buckets. A mark records that a previous
insertion passed a bucket. The mark can outlive that insertion. Thus a
vacancy is usable for insertion, but an unsuccessful lookup can stop
early only at an unmarked bucket.

The entries contain identities and short tags. The filter can nominate
arbitrarily many candidates. A hit always compares the full key, which
includes allocation identity or a scope when those are observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BucketProbe

variable {Bucket Key Id Tag : Type}

structure Entry (Id Tag : Type) where
  id : Id
  tag : Tag
  deriving DecidableEq

structure Table (Bucket Id Tag : Type) where
  row : Bucket → List (Entry Id Tag)
  overflow : Bucket → Bool

structure Layout (Bucket Key Id Tag : Type) where
  key : Id → Key
  path : Key → List Bucket
  candidate : Tag → Key → Bool

def Stored (t : Table Bucket Id Tag) (id : Id) : Prop :=
  ∃ b e, e ∈ t.row b ∧ e.id = id

def Reach (t : Table Bucket Id Tag) (path : List Bucket) (dest : Bucket) : Prop :=
  ∃ before after, path = before ++ dest :: after ∧ ∀ b ∈ before, t.overflow b = true

/-- Nothing constrains a filter hit on an unrelated key. -/
def Visible (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) : Prop :=
  ∀ b e, e ∈ t.row b →
    p.candidate e.tag (p.key e.id) = true ∧ Reach t (p.path (p.key e.id)) b

def Canonical (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) : Prop :=
  ∀ i j, Stored t i → Stored t j → p.key i = p.key j → i = j

def Fits (ways : Nat) (t : Table Bucket Id Tag) : Prop :=
  ∀ b, (t.row b).length ≤ ways

variable {t u : Table Bucket Id Tag} {p : Layout Bucket Key Id Tag} {b : Bucket}
  {e : Entry Id Tag} {i j : Id} {k : Key} {bs : List Bucket} {ways : Nat}

section Lookup

variable [DecidableEq Key]

def hit (p : Layout Bucket Key Id Tag) (k : Key) (e : Entry Id Tag) : Bool :=
  p.candidate e.tag k && decide (p.key e.id = k)

def probe (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) (k : Key) :
    List Bucket → Option Id
  | [] => none
  | b :: rest =>
    match (t.row b).find? (hit p k) with
    | some e => some e.id
    | none => if t.overflow b then probe p t k rest else none

def lookup (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) (k : Key) : Option Id :=
  probe p t k (p.path k)

/-- A bad hint or placement can hide an entry but can never justify an
answer at a different key. -/
theorem sound (h : probe p t k bs = some i) : Stored t i ∧ p.key i = k := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [probe] at h
    cases f : (t.row b).find? (hit p k) with
    | some e =>
      rw [f] at h
      have same : e.id = i := Option.some.inj h
      subst i
      have yes : hit p k e = true := List.find?_some f
      simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at yes
      exact ⟨⟨b,e,List.mem_of_find?_eq_some f,rfl⟩, yes.2⟩
    | none =>
      simp only [f] at h
      split at h
      · exact ih h
      · contradiction

/-- Search reaches a particular bucket, or succeeds earlier. -/
theorem found (path : Reach t bs b) (mem : e ∈ t.row b) (yes : hit p k e = true) :
    ∃ i, probe p t k bs = some i := by
  obtain ⟨before,after,rfl,carries⟩ := path
  induction before with
  | nil =>
    simp only [List.nil_append,probe]
    cases f : (t.row b).find? (hit p k) with
    | some entry => exact ⟨_,rfl⟩
    | none =>
      have no := List.find?_eq_none.mp f e mem
      simp [yes] at no
  | cons head rest ih =>
    rw [List.cons_append,probe]
    cases (t.row head).find? (hit p k) with
    | some entry => exact ⟨_,rfl⟩
    | none =>
      simp only [carries _ List.mem_cons_self, ↓reduceIte]
      exact ih fun i h => carries _ (List.mem_cons_of_mem _ h)

theorem present_iff (ok : Visible p t) (k : Key) :
    (∃ i, lookup p t k = some i) ↔ ∃ i, Stored t i ∧ p.key i = k := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,sound h⟩
  · rintro ⟨i,⟨b,e,mem,rfl⟩,rfl⟩
    obtain ⟨tag,path⟩ := ok b e mem
    exact found path mem (by simp [hit,tag])

theorem lookup_iff (ok : Visible p t) (unique : Canonical p t) :
    lookup p t k = some i ↔ Stored t i ∧ p.key i = k := by
  refine ⟨fun h => sound h, fun ⟨stored,eq⟩ => ?_⟩
  obtain ⟨j,h⟩ := (present_iff ok k).mpr ⟨i,stored,eq⟩
  obtain ⟨present,key⟩ := sound h
  exact h.trans (congrArg some (unique _ _ present stored (key.trans eq.symm)))

/-- The scan is finite even if every mark remains set. -/
def inspected (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) (k : Key) :
    List Bucket → Nat
  | [] => 0
  | b :: rest =>
    1 + if ((t.row b).find? (hit p k)).isNone && t.overflow b then inspected p t k rest else 0

theorem bounded (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) (k : Key)
    (path : List Bucket) : inspected p t k path ≤ path.length := by
  induction path with
  | nil => exact le_rfl
  | cons b rest ih =>
    rw [inspected, List.length_cons]
    split <;> omega

end Lookup

/-- The order inside a bucket need not be stable. Its last entry fills
the vacated position, shortening the packed row by one. -/
def compact (before after : List (Entry Id Tag)) : List (Entry Id Tag) :=
  match after.reverse with
  | [] => before
  | z :: zs => before ++ z :: zs.reverse

theorem compact_perm (before after : List (Entry Id Tag)) :
    (compact before after).Perm (before ++ after) := by
  induction after using List.reverseRecOn with
  | nil => simp [compact]
  | append_singleton xs x _ =>
    rw [compact, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [List.reverse_reverse]
    exact (List.perm_append_comm (l₁ := [x]) (l₂ := xs)).append_left before

theorem compact_mem {before after : List (Entry Id Tag)} :
    e ∈ compact before after ↔ e ∈ before ∨ e ∈ after := by
  rw [(compact_perm before after).mem_iff, List.mem_append]

section Edit

variable [DecidableEq Bucket]

def remove (t : Table Bucket Id Tag) (b : Bucket) (before after : List (Entry Id Tag)) :
    Table Bucket Id Tag :=
  { t with row := Function.update t.row b (compact before after) }

/-- Shrinking a bucket must keep its overflow bit. An empty bucket
may still lie on the itinerary of a different object's lookup. -/
theorem subset_remove {before after : List (Entry Id Tag)}
    (atSlot : t.row b = before ++ e :: after) (d : Bucket) (entry : Entry Id Tag)
    (present : entry ∈ (remove t b before after).row d) : entry ∈ t.row d := by
  by_cases same : d = b
  · subst d
    rw [atSlot, List.mem_append, List.mem_cons]
    simp only [remove, Function.update_self, compact_mem] at present
    exact present.imp_right Or.inr
  · simpa [remove,same] using present

theorem remove_visible {before after : List (Entry Id Tag)}
    (ok : Visible p t) (atSlot : t.row b = before ++ e :: after) :
    Visible p (remove t b before after) := by
  intro d entry here
  exact ok d entry (subset_remove atSlot d entry here)

theorem remove_fits {before after : List (Entry Id Tag)}
    (room : Fits ways t) (atSlot : t.row b = before ++ e :: after) :
    Fits ways (remove t b before after) := by
  intro d
  by_cases same : d = b
  · subst d
    have old := room b
    rw [atSlot,List.length_append, List.length_cons] at old
    simp only [remove, Function.update_self, (compact_perm before after).length_eq, List.length_append]
    omega
  · simpa [remove,same] using room d

theorem stored_remove {before after : List (Entry Id Tag)}
    (atSlot : t.row b = before ++ e :: after) (i : Id) :
    Stored t i ↔ i = e.id ∨ Stored (remove t b before after) i := by
  constructor
  · rintro ⟨d,a,mem,rfl⟩
    by_cases same : d = b
    · subst d
      rw [atSlot, List.mem_append, List.mem_cons] at mem
      rcases mem with pre | rfl | post
      · exact .inr ⟨b,a,by simp [remove,compact_mem,pre],rfl⟩
      · exact .inl rfl
      · exact .inr ⟨b,a,by simp [remove,compact_mem,post],rfl⟩
    · exact .inr ⟨d,a,by simpa [remove,same] using mem,rfl⟩
  · rintro (rfl | ⟨d,a,mem,rfl⟩)
    · exact ⟨b,e,by simp [atSlot],rfl⟩
    · exact ⟨d,a,subset_remove atSlot d a mem,rfl⟩

theorem remove_canonical {before after : List (Entry Id Tag)}
    (unique : Canonical p t) (atSlot : t.row b = before ++ e :: after) :
    Canonical p (remove t b before after) :=
  fun i j hi hj => unique i j ((stored_remove atSlot i).mpr (.inr hi))
    ((stored_remove atSlot j).mpr (.inr hj))

/-- Select the first vacancy and record only the prefix that this
insertion must cross. An exhausted path requests another layout. -/
def vacancy (ways : Nat) (t : Table Bucket Id Tag) :
    List Bucket → Option (List Bucket × Bucket)
  | [] => none
  | b :: rest =>
    if (t.row b).length < ways then some ([], b)
    else (vacancy ways t rest).map fun (before, dest) => (b :: before, dest)

omit [DecidableEq Bucket] in
theorem vacancy_iff {before : List Bucket} :
    vacancy ways t bs = some (before, b) ↔
      (∃ after, bs = before ++ b :: after) ∧ (t.row b).length < ways ∧
        ∀ d ∈ before, ways ≤ (t.row d).length := by
  induction bs generalizing before with
  | nil => cases before <;> simp [vacancy]
  | cons d rest ih =>
    cases before with
    | nil =>
      simp only [vacancy, List.nil_append, List.cons.injEq]
      split
      · next room => simp [eq_comm]; rintro rfl; exact room
      · next full =>
        cases vacancy ways t rest <;> simp <;> grind
    | cons h tail =>
      simp only [vacancy, List.cons_append, List.cons.injEq]
      split
      · next room => simp; grind
      · next full =>
        simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, List.cons.injEq]
        grind

omit [DecidableEq Bucket] in
theorem full_iff :
    vacancy ways t bs = none ↔ ∀ d ∈ bs, ways ≤ (t.row d).length := by
  induction bs with
  | nil => simp [vacancy]
  | cons d rest ih =>
    rw [vacancy, List.forall_mem_cons]
    split <;> simp_all

/-- Promote the overflow marks of earlier buckets, preserving the
visibility of all earlier objects even across a deletion gap. -/
def place (t : Table Bucket Id Tag) (before : List Bucket) (dest : Bucket) (e : Entry Id Tag) :
    Table Bucket Id Tag where
  row := Function.update t.row dest (e :: t.row dest)
  overflow i := decide (i ∈ before) || t.overflow i

variable {before : List Bucket}

theorem place_mem {q : Bucket} {a : Entry Id Tag} :
    a ∈ (place t before b e).row q ↔ (q = b ∧ a = e) ∨ a ∈ t.row q := by
  by_cases same : q = b <;> simp [same,place]

theorem stored_place :
    Stored (place t before b e) i ↔ i = e.id ∨ Stored t i := by
  constructor
  · rintro ⟨q,a,mem,rfl⟩
    rcases place_mem.mp mem with ⟨_, rfl⟩ | prior
    · exact .inl rfl
    · exact .inr ⟨q,a,prior,rfl⟩
  · rintro (rfl | ⟨q,a,mem,rfl⟩)
    · exact ⟨b,e,place_mem.mpr (.inl ⟨rfl,rfl⟩),rfl⟩
    · exact ⟨q,a,place_mem.mpr (.inr mem),rfl⟩

theorem place_visible (ok : Visible p t) (tag : p.candidate e.tag (p.key e.id) = true)
    (room : vacancy ways t (p.path (p.key e.id)) = some (before,b)) :
    Visible p (place t before b e) := by
  intro q a mem
  rcases place_mem.mp mem with ⟨eq,rfl⟩ | prior
  · obtain ⟨rest, r⟩ := (vacancy_iff.mp room).1
    subst q
    exact ⟨tag,before,rest,r,fun i h => by simp [place,h]⟩
  · obtain ⟨test,front,rest,path,old⟩ := ok q a prior
    exact ⟨test,front,rest,path,fun i h => by simp [place,old i h]⟩

theorem place_fits (fits : Fits ways t) (room : vacancy ways t bs = some (before,b)) :
    Fits ways (place t before b e) := by
  intro q
  by_cases same : q = b
  · subst q
    simpa [place] using (vacancy_iff.mp room).2.1
  · simpa [place,same] using fits q

/-- Look up the key completely before using a hole for insertion. -/
theorem place_canonical [DecidableEq Key] (ok : Visible p t) (unique : Canonical p t)
    (miss : lookup p t (p.key e.id) = none) :
    Canonical p (place t before b e) := by
  have fresh : ∀ i, Stored t i → p.key i ≠ p.key e.id := by
    intro i has same
    obtain ⟨id,hit⟩ := (present_iff ok _).mpr ⟨i,has,same⟩
    rw [miss] at hit
    contradiction
  intro i j hi hj eq
  rcases stored_place.mp hi with rfl | oldi <;> rcases stored_place.mp hj with rfl | oldj
  · rfl
  · exact (fresh _ oldj eq.symm).elim
  · exact (fresh _ oldi eq).elim
  · exact unique _ _ oldi oldj eq

/-- Erasing a different key leaves the lookup result unchanged,
including a hit stored beyond the erased position. -/
theorem remove_other [DecidableEq Key] {before after : List (Entry Id Tag)}
    (ok : Visible p t) (unique : Canonical p t)
    (atSlot : t.row b = before ++ e :: after) (other : p.key e.id ≠ k) :
    lookup p (remove t b before after) k = lookup p t k := by
  apply Option.ext
  intro id
  rw [lookup_iff (remove_visible ok atSlot) (remove_canonical unique atSlot),
      lookup_iff ok unique, stored_remove atSlot]
  constructor
  · exact fun ⟨stored,eq⟩ => ⟨.inr stored, eq⟩
  · rintro ⟨same | stored,eq⟩
    · subst id
      contradiction
    · exact ⟨stored,eq⟩

end Edit

section Repack

variable [DecidableEq Bucket] [DecidableEq Key]

/-- Insert only after determining that no equal key already exists.
A vacancy encountered before an overflow mark is insufficient evidence. -/
def insertFresh (ways : Nat) (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag)
    (e : Entry Id Tag) : Option (Table Bucket Id Tag) := do
  guard (p.candidate e.tag (p.key e.id))
  guard (lookup p t (p.key e.id)).isNone
  let (before,b) ← vacancy ways t (p.path (p.key e.id))
  return place t before b e

theorem inserted (ok : Visible p t) (unique : Canonical p t) (fit : Fits ways t)
    (done : insertFresh ways p t e = some u) :
    Visible p u ∧ Canonical p u ∧ Fits ways u ∧ ∀ i, Stored u i ↔ i = e.id ∨ Stored t i := by
  by_cases check : p.candidate e.tag (p.key e.id) = true
  · cases prior : lookup p t (p.key e.id) with
    | some i => simp [insertFresh, check, prior] at done
    | none =>
      cases available : vacancy ways t (p.path (p.key e.id)) with
      | none => simp [insertFresh, check, prior, available] at done
      | some atBucket =>
        obtain ⟨before, dest⟩ := atBucket
        simp [insertFresh, check, prior, available] at done
        subst u
        exact ⟨place_visible ok check available, place_canonical ok unique prior,
          place_fits fit available, fun _ => stored_place⟩
  · simp [insertFresh, check] at done

/-- All construction is private. A failure at any point returns no
partial candidate. -/
def populate (ways : Nat) (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag) :
    List (Entry Id Tag) → Option (Table Bucket Id Tag)
  | [] => some t
  | e :: rest => (insertFresh ways p t e).bind fun u => populate ways p u rest

theorem populated (ok : Visible p t) (unique : Canonical p t) (fit : Fits ways t)
    {entries : List (Entry Id Tag)} (done : populate ways p t entries = some u) :
    Visible p u ∧ Canonical p u ∧ Fits ways u ∧ ∀ i, Stored u i ↔ i ∈ entries.map Entry.id ∨ Stored t i := by
  induction entries generalizing t with
  | nil =>
    cases done
    exact ⟨ok,unique,fit,fun _ => by simp⟩
  | cons e rest ih =>
    rw [populate] at done
    obtain ⟨table,added,complete⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨v,c,b,extra⟩ := inserted ok unique fit added
    obtain ⟨ok',unique',fits',all⟩ := ih v c b complete
    refine ⟨ok',unique',fits',fun i => ?_⟩
    rw [all,extra,List.map_cons,List.mem_cons]
    tauto

def emptyTable : Table Bucket Id Tag := ⟨fun _ => [], fun _ => false⟩

theorem built {entries : List (Entry Id Tag)} (done : populate ways p emptyTable entries = some u) :
    Visible p u ∧ Canonical p u ∧ Fits ways u ∧ ∀ i, Stored u i ↔ i ∈ entries.map Entry.id := by
  have none : ∀ i, ¬ Stored (emptyTable : Table Bucket Id Tag) i := by simp [Stored,emptyTable]
  obtain ⟨ok,unique,fit,all⟩ := populated (by simp [Visible,emptyTable])
    (fun i _ h => (none i h).elim) (by simp [Fits,emptyTable]) done
  exact ⟨ok,unique,fit,fun i => (all i).trans (or_iff_left (none i))⟩

omit [DecidableEq Bucket] in
/-- The destination may use a different number of buckets, a different
itinerary and a different tag type. The key must be stable only on the
identities retained by the source. -/
theorem repack {B' T' : Type} [DecidableEq B'] {dest : Table B' Id T'}
    (ok : Visible p t) (unique : Canonical p t) (q : Layout B' Key Id T')
    (stable : ∀ i, Stored t i → p.key i = q.key i)
    (entries : List (Entry Id T')) (complete : ∀ i, i ∈ entries.map Entry.id ↔ Stored t i)
    (done : populate ways q emptyTable entries = some dest) (k : Key) :
    lookup q dest k = lookup p t k := by
  obtain ⟨v,c,_,stored⟩ := built done
  apply Option.ext
  intro i
  rw [lookup_iff v c, lookup_iff ok unique, stored, complete]
  exact and_congr_right fun h => by rw [stable i h]

/-- Publish the new directory only once all insertions have succeeded. -/
def rebuild (ways : Nat) (p : Layout Bucket Key Id Tag) (t : Table Bucket Id Tag)
    (entries : List (Entry Id Tag)) : Table Bucket Id Tag :=
  (populate ways p emptyTable entries).getD t

theorem rebuild_exact (ok : Visible p t) (unique : Canonical p t)
    (entries : List (Entry Id Tag)) (complete : ∀ i, i ∈ entries.map Entry.id ↔ Stored t i)
    (k : Key) : lookup p (rebuild ways p t entries) k = lookup p t k := by
  unfold rebuild
  cases done : populate ways p emptyTable entries with
  | none => rfl
  | some dest => exact repack ok unique p (fun _ _ => rfl) entries complete done k

end Repack

namespace Controls

/-- Deliberate collisions. Both objects use the last bucket as home,
wrap to the first bucket, and have identical tags. -/
def layout : Layout Bool Nat Nat Bool where
  key i := i
  path _ := [true,false]
  candidate tag _ := tag

def first : Entry Nat Bool := ⟨7,true⟩
def second : Entry Nat Bool := ⟨9,true⟩

def hidden : Table Bool Nat Bool where
  row b := if b then [] else [second]
  overflow b := b

theorem crosses_hole :
    lookup layout hidden 9 = some 9 ∧
    lookup { layout with candidate := fun _ _ => true } hidden 7 = none ∧
    lookup layout { hidden with overflow := fun _ => false } 9 = none := by
  decide +kernel

/-- A false negative in the filter loses an otherwise reachable hit. -/
theorem missing_tag :
    Stored hidden 9 ∧ lookup { layout with candidate := fun _ _ => false } hidden 9 = none := by
  refine ⟨⟨false,second,?_,rfl⟩,?_⟩ <;> decide +kernel

theorem vacancy_is_not_absence :
    vacancy 1 hidden (layout.path 9) = some ([],true) ∧
      insertFresh 1 layout hidden second = none := by
  constructor
  · decide +kernel
  · simp [insertFresh, show layout.key second.id = 9 by decide, crosses_hole.1]

theorem all_marked :
    let t := { hidden with overflow := fun _ => true }
    inspected layout t 4 (layout.path 4) = 2 ∧ lookup layout t 4 = none := by
  decide +kernel

theorem packed_delete :
    compact [first] [first,second] = [first,second,first] ∧
    compact [second] [] = [second] := by
  decide +kernel

theorem collision_and_rollback :
    lookup layout (rebuild 1 layout hidden [first,second]) 7 = some 7 ∧
    lookup layout (rebuild 1 layout hidden [first,second]) 9 = some 9 ∧
    lookup layout (rebuild 1 layout hidden [first,second,⟨12,true⟩]) 7 = none ∧
    lookup layout (rebuild 1 layout hidden [first,second,⟨12,true⟩]) 9 = some 9 := by
  decide +kernel

end Controls

end Mettapedia.Machines.BucketProbe
