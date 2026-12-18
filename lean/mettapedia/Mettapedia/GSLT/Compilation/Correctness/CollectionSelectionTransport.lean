module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

/-!
# Transport of occurrence selections across collection presentations

A map can renumber a bag arbitrarily while keeping its occurrences
distinct. Vectors require order, and sets allow identification. In a
match with a remainder, new occurrences can be left untouched. The
target derives its choice digits from the moved selections. A raw
word by itself is meaningful only in its original menus.

A specified occurrence map translates a proof deterministically.
When only the action on values is given, `Bag.check_iff` recognizes
all images along label-preserving bijections of slots. These form one
orbit of the equal target copies. Shared uses can require a single
bijection for the entire family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

structure Placement where
  position : ℕ → ℕ
  extra : Pool

namespace Placement

def pool (m : Placement) (p : Pool) := p.image m.position ∪ m.extra

def move (m : Placement) (a : Split) : Split :=
  ⟨a.picked.image m.position, m.pool a.rest⟩

def thenPlace (m n : Placement) : Placement :=
  ⟨n.position ∘ m.position,n.pool m.extra⟩

def identity : Placement := ⟨id,∅⟩

variable {m n : Placement} {k : CollType} {closed : Bool} {p q : Pool} {a : Split}

/-- New positions are permitted only with a remainder. A set can
identify positions even across the two sides of the split. -/
structure Fits (m : Placement) (k : CollType) (closed : Bool) (p : Pool) : Prop where
  complete : closed = true → m.extra = ∅
  distinct : k ≠ .hashSet → Set.InjOn m.position (↑p)
  separate : k ≠ .hashSet → Disjoint (p.image m.position) m.extra
  ordered : k = .vec → StrictMonoOn m.position (↑p)
  later : k = .vec → ∀ i ∈ p, ∀ j ∈ m.extra, m.position i < j

theorem Fits.smaller (ok : m.Fits k closed p) (sub : q ⊆ p) : m.Fits k closed q :=
  ⟨ok.complete,fun h => (ok.distinct h).mono sub,
    fun h => Disjoint.mono_left (Finset.image_mono _ sub) (ok.separate h),
    fun h _ hx _ hy e => ok.ordered h (sub hx) (sub hy) e,fun h x hx => ok.later h x (sub hx)⟩

theorem pool_comp (m n : Placement) (p : Pool) :
    (m.thenPlace n).pool p = n.pool (m.pool p) := by
  simp [pool,thenPlace,Finset.image_union,Finset.image_image,Finset.union_assoc]

theorem move_comp (m n : Placement) (a : Split) :
    (m.thenPlace n).move a = n.move (m.move a) := by
  unfold move
  simp only [pool_comp,Finset.image_image]
  rfl

theorem identity_fits (k : CollType) (closed : Bool) (p : Pool) :
    identity.Fits k closed p := by
  refine ⟨fun _ => rfl,fun _ _ _ _ _ eq => eq, fun _ => Finset.disjoint_empty_right _,
    fun _ _ _ _ _ lt => lt,fun _ _ _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem into (m : Placement) {x : ℕ} (here : x ∈ p) : m.position x ∈ m.pool p :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ here)

theorem Fits.comp (first : m.Fits k closed p) (next : n.Fits k closed (m.pool p)) :
    (m.thenPlace n).Fits k closed p := by
  constructor
  · intro noRest
    simp [thenPlace,pool,first.complete noRest,next.complete noRest]
  · intro linear i hi j hj eq
    exact first.distinct linear hi hj
      (next.distinct linear (into m hi) (into m hj) eq)
  · intro linear
    apply Finset.disjoint_left.mpr
    intro x h g
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp g with old | new
    · obtain ⟨j,hj,same⟩ := Finset.mem_image.mp old
      have clash : j = m.position i :=
        next.distinct linear (Finset.mem_union_right _ hj) (into m hi) same
      exact Finset.disjoint_left.mp (first.separate linear)
        (Finset.mem_image_of_mem _ hi) (clash ▸ hj)
    · exact Finset.disjoint_left.mp (next.separate linear) (Finset.mem_image_of_mem _ (into m hi)) new
  · intro vec i hi j hj lt
    exact next.ordered vec (into m hi) (into m hj) (first.ordered vec hi hj lt)
  · intro vec i hi j hj
    rcases Finset.mem_union.mp hj with old | new
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp old
      exact next.ordered vec (into m hi) (Finset.mem_union_right _ hz) (first.later vec i hi z hz)
    · exact next.later vec _ (into m hi) _ new

private theorem map_list (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map f).toFinset = xs.toFinset.image f := by
  ext i
  simp

/-- A vector placement takes the ordered list to its image,
followed by the newly appended positions. -/
theorem vector (ok : m.Fits .vec closed p) :
    positions (m.pool p) = (positions p).map m.position ++ positions m.extra := by
  let ys := (positions p).map m.position ++ positions m.extra
  have membership : ys.toFinset = m.pool p := by
    simp [ys,pool,positions,map_list]
  have first : ((positions p).map m.position).Nodup :=
    List.Nodup.map_on (fun _ hx _ hy =>
      ok.distinct (by decide) (by simpa [positions] using hx) (by simpa [positions] using hy))
      (Finset.sort_nodup ..)
  have last : ∀ i ∈ (positions p).map m.position, ∀ j ∈ positions m.extra, i < j := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact ok.later rfl _ (by simpa [positions] using hx) _ (by simpa [positions] using hj)
  have unique : ys.Nodup := List.nodup_append.mpr
    ⟨first,Finset.sort_nodup ..,fun _ hi _ hj => (last _ hi _ hj).ne⟩
  have sorted : ys.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, Finset.pairwise_sort ..,
      fun i hi j hj => (last i hi j hj).le⟩
    exact (Finset.pairwise_sort p (· ≤ ·)).imp_of_mem
      (fun hi hj h => (ok.ordered rfl).monotoneOn (Finset.mem_sort .. |>.mp hi)
        (Finset.mem_sort .. |>.mp hj) h)
  exact (congrArg positions membership.symm).trans ((List.toFinset_sort _ unique).mpr sorted)

theorem segment_move (ok : m.Fits .vec closed p) {i : ℕ} (bound : i ≤ p.card) :
    m.move (segment p i) = segment (m.pool p) i := by
  have size : i ≤ ((positions p).map m.position).length := by simpa [positions] using bound
  unfold segment move
  rw [vector ok, List.take_append_of_le_length size, List.drop_append_of_le_length size,
    ← List.map_take, ← List.map_drop, List.toFinset_append,map_list,map_list]
  simp [pool,positions]

theorem rest_subset {k : CollType} (ok : (allGroups k p).admits a) : a.rest ⊆ p := by
  cases k with
  | vec =>
    obtain ⟨i,_,rfl⟩ : ∃ i ≤ p.card, a = segment p i := ok
    intro x h
    exact (Finset.mem_sort ..).mp (List.mem_of_mem_drop (List.mem_toFinset.mp h))
  | hashBag | hashSet =>
    have e : a.picked ∪ a.rest = p := ok.1
    exact e ▸ Finset.subset_union_right

theorem Fits.groups (ok : m.Fits k closed p) (take : (allGroups k p).admits a) :
    (allGroups k (m.pool p)).admits (m.move a) := by
  cases k with
  | vec =>
    obtain ⟨i,le,rfl⟩ : ∃ i ≤ p.card, a = segment p i := take
    have lower : (p.image m.position).card ≤ (m.pool p).card :=
      Finset.card_le_card Finset.subset_union_left
    rw [Finset.card_image_of_injOn (ok.distinct (by decide))] at lower
    exact ⟨i,le.trans lower,segment_move ok le⟩
  | hashSet =>
    have e : a.picked ∪ a.rest = p := take.1
    refine ⟨?_, Or.inl rfl⟩
    simp [move,pool, ← e, Finset.image_union, Finset.union_assoc]
  | hashBag =>
    have c : a.covers false p := take
    have apart := c.2.resolve_left (by decide)
    constructor
    · simp [move,pool, ← c.1, Finset.image_union, Finset.union_assoc]
    · refine Or.inr (Finset.disjoint_left.mpr ?_)
      intro y h g
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have here : i ∈ p := c.1 ▸ Finset.mem_union_left _ hi
      rcases Finset.mem_union.mp g with old | new
      · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp old
        have eq := ok.distinct (by decide) (rest_subset (k := .hashBag) take hj) here e
        exact Finset.disjoint_left.mp apart hi (eq ▸ hj)
      · exact Finset.disjoint_left.mp (ok.separate (by decide)) (Finset.mem_image_of_mem _ here) new

/-- Single-member constraints survive even when a set map
identifies two different positions. -/
theorem Fits.aligns (ok : m.Fits k closed p) {fs : List Field} {as : List Split}
    (valid : Aligns k closed fs p as) :
    Aligns k closed fs (m.pool p) (as.map m.move) := by
  induction fs generalizing p as with
  | nil =>
    obtain ⟨rfl,z⟩ := valid
    exact ⟨rfl,fun c => by simp [pool,z c,ok.complete c]⟩
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons h t =>
      obtain ⟨⟨one,arity⟩,tail⟩ := valid
      refine ⟨⟨ok.groups one,?_⟩,ih (ok.smaller (rest_subset one)) tail⟩
      intro rigid
      obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (arity rigid)
      simp [move,eq]

#print axioms Fits.aligns

/-- A proof address can be read in its original presentation, then
written in a new one. Failed reads have no image. -/
def translate (m : Placement) (k : CollType) (closed : Bool) (fs : List Field) (p : Pool)
    (ds : Word) : Option Word :=
  ((align k closed fs p).finish ds).map fun steps =>
    (align k closed fs (m.pool p)).path (steps.map m.move)

variable {fs : List Field} {as bs : List Split} {ds es : Word}

theorem Fits.recode (ok : m.Fits k closed p)
    (h : (align k closed fs p).finish ds = some as) :
    (align k closed fs (m.pool p)).finish ((align k closed fs (m.pool p)).path (as.map m.move)) =
      some (as.map m.move) :=
  positions_iff.mpr ⟨ok.aligns (positions_iff.mp h).1,rfl⟩

theorem Fits.read_image (ok : m.Fits k closed p)
    (h : (align k closed fs p).finish ds = some as)
    (image : m.translate k closed fs p ds = some es) :
    (align k closed fs (m.pool p)).finish es = some (as.map m.move) := by
  simp only [translate,h,Option.map_some,Option.some.injEq] at image
  exact image ▸ ok.recode h

theorem translate_identity (h : (align k closed fs p).finish ds = some as) :
    identity.translate k closed fs p ds = some ds := by
  have move_id : identity.move = id := by
    funext a
    simp [move,pool,identity]
  have same : identity.pool p = p := by simp [pool,identity]
  simp only [translate,h,Option.map_some,move_id,same,List.map_id]
  exact congrArg some (positions_iff.mp h).2.symm

/-- Passing through a stage never reselects an alternative proof. -/
theorem translate_comp (ok : m.Fits k closed p) (n : Placement) :
    (m.thenPlace n).translate k closed fs p ds =
      (m.translate k closed fs p ds).bind (n.translate k closed fs (m.pool p)) := by
  cases h : (align k closed fs p).finish ds with
  | none => simp [translate,h]
  | some steps =>
    have moves : (m.thenPlace n).move = n.move ∘ m.move := funext (move_comp m n)
    simp only [translate,h,Option.map_some,Option.bind_some,ok.recode h,pool_comp,moves,
      List.map_map]

/-- Exactly the identifications made by the position map are visible
in the translated choice words. -/
theorem Fits.image_eq (ok : m.Fits k closed p)
    (h : (align k closed fs p).finish ds = some as)
    (g : (align k closed fs p).finish es = some bs) :
    m.translate k closed fs p ds = m.translate k closed fs p es ↔ as.map m.move = bs.map m.move := by
  simp only [translate,h,g,Option.map_some,Option.some.injEq]
  refine ⟨fun eq => ?_,congrArg _⟩
  have r := ok.recode h
  rw [eq,ok.recode g] at r
  exact (Option.some.inj r).symm

#print axioms Fits.read_image
#print axioms translate_comp
#print axioms Fits.image_eq
private theorem recover (inj : Set.InjOn m.position (↑p : Set ℕ))
    (sep : Disjoint (p.image m.position) q) {u : Pool} (sub : u ⊆ p) {x : ℕ} (here : x ∈ p) :
    m.position x ∈ u.image m.position ∪ q ↔ x ∈ u := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with old | new
    · obtain ⟨y,hy,e⟩ := Finset.mem_image.mp old
      exact inj (sub hy) here e ▸ hy
    · exact (Finset.disjoint_left.mp sep (Finset.mem_image_of_mem _ here) new).elim
  · exact fun h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem picked_subset (ok : (allGroups k p).admits a) : a.picked ⊆ p := by
  cases k with
  | vec =>
    obtain ⟨i,_,rfl⟩ : ∃ i ≤ p.card, a = segment p i := ok
    intro x h
    exact (Finset.mem_sort ..).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  | hashBag | hashSet =>
    have e : a.picked ∪ a.rest = p := ok.1
    exact e ▸ Finset.subset_union_left

private theorem recover_part (inj : Set.InjOn m.position (↑p : Set ℕ))
    (sep : Disjoint (p.image m.position) q) {u v : Pool} (hu : u ⊆ p) (hv : v ⊆ p)
    (eq : u.image m.position ∪ q = v.image m.position ∪ q) : u = v := by
  ext x
  by_cases hx : x ∈ p
  · rw [← recover inj sep hu hx,eq,recover inj sep hv hx]
  · exact iff_of_false (mt (@hu x) hx) (mt (@hv x) hx)

theorem recover_steps (inj : Set.InjOn m.position (↑p : Set ℕ))
    (sep : Disjoint (p.image m.position) m.extra)
    (h : Aligns k closed fs p as) (g : Aligns k closed fs p bs)
    (eq : as.map m.move = bs.map m.move) : as = bs := by
  induction fs generalizing p as bs with
  | nil => exact h.1.trans g.1.symm
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a t =>
      cases bs with
      | nil => contradiction
      | cons b u =>
        obtain ⟨⟨ha,_⟩,ht⟩ := h
        obtain ⟨⟨hb,_⟩,hu⟩ := g
        obtain ⟨e,et⟩ := List.cons.inj eq
        have first := recover_part inj (Finset.disjoint_empty_right _)
          (picked_subset ha) (picked_subset hb) (congrArg (·.picked ∪ (∅ : Pool)) e)
        have last := recover_part inj sep (rest_subset ha) (rest_subset hb) (congrArg Split.rest e)
        have ab : a = b := by cases a; cases b; congr
        subst b
        exact congrArg (a :: ·) (ih (inj.mono (rest_subset ha))
          (Disjoint.mono_left (Finset.image_mono _ (rest_subset ha)) sep) ht hu et)

/-- Two different complete words for a bag or vector cannot become
one word after reordering or adding a disjoint remainder. -/
theorem Fits.faithful (ok : m.Fits k closed p) (linear : k ≠ .hashSet)
    (h : (align k closed fs p).finish ds = some as)
    (g : (align k closed fs p).finish es = some bs) :
    m.translate k closed fs p ds = m.translate k closed fs p es ↔ ds = es := by
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have ab := recover_steps (ok.distinct linear) (ok.separate linear)
    (positions_iff.mp h).1 (positions_iff.mp g).1 ((ok.image_eq h g).mp e)
  rw [(positions_iff.mp h).2,(positions_iff.mp g).2,ab]

#print axioms Fits.faithful
/-- Collapsing two set positions is legal. Consuming either and
leaving the other then denotes *retaining* the sole image. -/
theorem merge_example :
    let m : Placement := ⟨fun _ => 0, ∅⟩
    let p : Pool := {0, 1}
    let a : List Split := [⟨{0},{1}⟩]
    let b : List Split := [⟨{1},{0}⟩]
    m.Fits .hashSet false p ∧ ¬m.Fits .hashBag false p ∧
    Aligns .hashSet false [.member] p a ∧ Aligns .hashSet false [.member] p b ∧
    a ≠ b ∧ a.map m.move = b.map m.move ∧ a.map m.move = [⟨{0},{0}⟩] := by
  dsimp only
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fit
    have e : (0 : ℕ) = 1 := fit.distinct (by decide) (by simp) (by simp) rfl
    contradiction
  · simp [Aligns,allGroups,groups,Split.covers]
  · simp [Aligns,allGroups,groups,Split.covers,Finset.pair_comm]
  · decide +kernel
  · simp [move,pool]
  · simp [move,pool]

theorem reversal :
    let m : Placement := ⟨fun x => 1 - x, ∅⟩
    let p : Pool := {0, 1}
    m.Fits .hashBag true p ∧ ¬ m.Fits .vec true p := by
  dsimp only
  refine ⟨⟨by simp,?_,by simp,by simp,by simp⟩,?_⟩
  · intro _ x hx y hy e
    simp at hx hy e
    omega
  · intro ok
    have h := ok.ordered rfl (show 0 ∈ (↑({0, 1} : Pool) : Set ℕ) by simp)
      (show 1 ∈ (↑({0, 1} : Pool) : Set ℕ) by simp) (by decide)
    exact absurd h (by decide)

#print axioms merge_example
#print axioms reversal

namespace Bag

variable {α β γ : Type} {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}
    {f : α → β} {g : β → γ} {i j : ℕ → ℕ} {r : Pool}

/-- A lift of the action on values assigns each occurrence its
own target. It may permute equal copies. -/
structure Lift (p q : Pool) (x : ℕ → α) (y : ℕ → β) (f : α → β) (i : ℕ → ℕ) : Prop where
  positions : Set.BijOn i (↑p) (↑q)
  value : ∀ a ∈ p, y (i a) = f (x a)

def rename (i : ℕ → ℕ) : Placement := ⟨i,∅⟩

theorem Lift.fits (h : Lift p q x y f i) : (rename i).Fits .hashBag closed p :=
  ⟨fun _ => rfl,fun _ => h.positions.injOn,by simp [rename],by simp,by simp⟩

theorem Lift.pool (h : Lift p q x y f i) : (rename i).pool p = q := by
  apply Finset.coe_injective
  simpa [rename,Placement.pool] using h.positions.image_eq

theorem Lift.comp (l : Lift p q x y f i) (h : Lift q r y z g j) :
    Lift p r x z (g ∘ f) (j ∘ i) :=
  ⟨h.positions.comp l.positions,fun a ha =>
    (h.value _ (l.positions.mapsTo ha)).trans (congrArg g (l.value a ha))⟩

/-- A permutation of labels can be realized by a bijection of
positions even when the labels repeat. -/
theorem permutation {a b : ℕ → α} :
    ((positions p).map a).Perm ((positions q).map b) ↔
      ∃ i : ℕ → ℕ, Set.BijOn i (↑p) (↑q) ∧ ∀ u ∈ p, b (i u) = a u := by
  constructor
  · intro order
    obtain ⟨ys,same,perm⟩ : ∃ ys : List ℕ, (positions p).map a = ys.map b ∧ ys.Perm (positions q) := by
      change Relation.Comp (fun l r => l = List.map b r) List.Perm _ _
      rw [List.eq_map_comp_perm]
      exact order
    have nd : ys.Nodup := perm.nodup_iff.mpr (Finset.sort_nodup ..)
    have len : (positions p).length = ys.length := by simpa using congrArg List.length same
    let i := fun x => ys[(positions p).idxOf x]?.getD 0
    have atPos (k : ℕ) (hk : k < (positions p).length) :
        i (positions p)[k] = ys[k]'(len ▸ hk) := by
      simp only [i,(Finset.sort_nodup p (· ≤ ·)).idxOf_getElem k hk,List.getElem?_eq_getElem
        (show k < ys.length from len ▸ hk),Option.getD_some]
    have sent : (positions p).map i = ys := by
      apply List.ext_getElem
      · rw [List.length_map,len]
      · intro k hk _
        rw [List.getElem_map,atPos]
    have eq : p.image i = q := by
      ext k
      have h : k ∈ (positions p).map i ↔ k ∈ positions q := by rw [sent,perm.mem_iff]
      simpa [positions] using h
    have bij : Set.BijOn i (↑p) (↑q) := by
      have inj : Set.InjOn i (↑p) := by
        rw [← sent] at nd
        intro u hu v hv e
        exact List.inj_on_of_nodup_map nd ((Finset.mem_sort ..).mpr hu) ((Finset.mem_sort ..).mpr hv) e
      rw [← eq, Finset.coe_image]
      exact inj.bijOn_image
    refine ⟨i,bij,?_⟩
    rw [← sent,List.map_map] at same
    exact fun u hu => ((List.map_inj_left.mp same) u ((Finset.mem_sort ..).mpr hu)).symm
  · rintro ⟨i,bij,matchAt⟩
    have mapped : (positions p).map a = ((positions p).map i).map b := by
      rw [List.map_map]
      exact List.map_congr_left fun u hu => (matchAt u ((Finset.mem_sort ..).mp hu)).symm
    rw [mapped]
    apply List.Perm.map
    have nd := List.Nodup.map_on (f := i) (fun _ hx _ hy =>
      bij.injOn ((Finset.mem_sort ..).mp hx) ((Finset.mem_sort ..).mp hy))
      (Finset.sort_nodup p (· ≤ ·))
    apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup ..)).mpr
    intro k
    simpa [positions] using (show k ∈ i '' (↑p) ↔ k ∈ (↑q : Set ℕ) by rw [bij.image_eq])

#print axioms permutation

/-- A column follows one original occurrence through all the
fields of the match. The two bits denote selection and survival. -/
def column (as : List Split) (u : ℕ) :=
  as.map fun a => (decide (u ∈ a.picked),decide (u ∈ a.rest))

private theorem image_part (bij : Set.BijOn i (↑p) (↑q)) {s t : Pool}
    (hs : s ⊆ p) (ht : t ⊆ q) :
    (∀ a ∈ p, i a ∈ t ↔ a ∈ s) ↔ t = s.image i := by
  have inside (a : ℕ) (ha : a ∈ p) : i a ∈ s.image i ↔ a ∈ s := by
    simpa using bij.injOn.mem_image_iff (show (↑s : Set ℕ) ⊆ ↑p from hs) ha
  constructor
  · intro test
    ext b
    by_cases h : b ∈ q
    · obtain ⟨a,ha,rfl⟩ := bij.surjOn h
      exact (test a ha).trans (inside a ha).symm
    · refine iff_of_false (mt (@ht b) h) ?_
      intro found
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp found
      exact h (bij.mapsTo (hs ha))
  · rintro rfl
    exact inside

private theorem columns (bij : Set.BijOn i (↑p) (↑q)) {s t : Pool}
    (hs : s ⊆ p) (ht : t ⊆ q)
    (left : Aligns .hashBag closed fs s as) (right : Aligns .hashBag closed fs t bs) :
    (∀ a ∈ p, column bs (i a) = column as a) ↔ bs = as.map (rename i).move := by
  induction fs generalizing s t as bs with
  | nil => simp [left.1,right.1,column]
  | cons f fs ih =>
    cases as with
    | nil => contradiction
    | cons a xs =>
      cases bs with
      | nil => contradiction
      | cons b ys =>
        obtain ⟨⟨ha,_⟩,hx⟩ := left
        obtain ⟨⟨hb,_⟩,hy⟩ := right
        have first := image_part bij ((picked_subset ha).trans hs) ((picked_subset hb).trans ht)
        have last := image_part bij ((rest_subset ha).trans hs) ((rest_subset hb).trans ht)
        have tail := ih ((rest_subset ha).trans hs) ((rest_subset hb).trans ht) hx hy
        simp only [column,List.map_cons,List.cons.injEq,Prod.mk.injEq,decide_eq_decide,
          forall_and] at tail ⊢
        rw [first,last,tail]
        cases b
        simp [rename,move,pool]

/-- A proposed target proof follows *some* lift. If a map of
occurrences is specified, its own `translate` is the stronger test. -/
def Image (p q : Pool) (x : ℕ → α) (y : ℕ → β) (f : α → β)
    (closed : Bool) (fs : List Field) (ds es : Word) : Prop :=
  ∃ i, Lift p q x y f i ∧ (rename i).translate .hashBag closed fs p ds = some es

theorem lift_iff :
    (∃ i, Lift p q x y f i) ↔
      ((positions p).map (f ∘ x)).Perm ((positions q).map y) := by
  rw [permutation]
  exact exists_congr fun _ => ⟨fun h => ⟨h.positions,h.value⟩,fun h => ⟨h.1,h.2⟩⟩

/-- Attach the first use's history to the value before checking
another use. Iterating this operation enforces one common occurrence
map for arbitrarily many matches of the same carrier. -/
def mark (x : ℕ → α) (as : List Split) (a : ℕ) := (x a,column as a)

theorem marked_iff (src : (align .hashBag closed fs p).finish ds = some as)
    (dst : (align .hashBag closed fs q).finish es = some bs) :
    Lift p q (mark x as) (mark y bs) (Prod.map f id) i ↔
      Lift p q x y f i ∧ (rename i).translate .hashBag closed fs p ds = some es := by
  constructor
  · rintro ⟨bij,along⟩
    have l : Lift p q x y f i := ⟨bij,fun a ha => congrArg Prod.fst (along a ha)⟩
    have rem := (columns bij (Finset.Subset.refl p) (Finset.Subset.refl q)
      (positions_iff.mp src).1 (positions_iff.mp dst).1).mp
      (fun a ha => congrArg Prod.snd (along a ha))
    refine ⟨l,?_⟩
    rw [translate,src,Option.map_some,l.pool,← rem,(positions_iff.mp dst).2]
  · rintro ⟨l,moved⟩
    have read := l.fits.read_image src moved
    rw [l.pool, dst] at read
    have col := (columns l.positions (Finset.Subset.refl p) (Finset.Subset.refl q)
      (positions_iff.mp src).1 (positions_iff.mp dst).1).mpr (Option.some.inj read)
    exact ⟨l.positions,fun a ha => Prod.ext (l.value a ha) (col a ha)⟩

def observations (p : Pool) (x : ℕ → α) (as : List Split) :=
  (positions p).map fun a => (x a,column as a)

/-- Comparing the decorated bags replaces the search over all
bijections. A single permutation must work for the whole word. -/
theorem image_iff (src : (align .hashBag closed fs p).finish ds = some as)
    (dst : (align .hashBag closed fs q).finish es = some bs) :
    Image p q x y f closed fs ds es ↔
      (observations p (f ∘ x) as).Perm (observations q y bs) := by
  have h := lift_iff (p := p) (q := q) (x := mark x as) (y := mark y bs) (f := Prod.map f id)
  simp only [marked_iff src dst] at h
  exact h

theorem Image.read (h : Image p q x y f closed fs ds es) :
    (∃ as, (align .hashBag closed fs p).finish ds = some as) ∧
    (∃ bs, (align .hashBag closed fs q).finish es = some bs) := by
  obtain ⟨i,l,send⟩ := h
  cases src : (align .hashBag closed fs p).finish ds with
  | none => simp [translate,src] at send
  | some steps =>
    have read := l.fits.read_image src send
    rw [l.pool] at read
    exact ⟨⟨_,rfl⟩,_,read⟩

def check [DecidableEq β] (p q : Pool) (x : ℕ → α) (y : ℕ → β) (f : α → β)
    (closed : Bool) (fs : List Field) (ds es : Word) : Bool :=
  match (align .hashBag closed fs p).finish ds, (align .hashBag closed fs q).finish es with
  | some a, some b => decide ((observations p (f ∘ x) a).Perm (observations q y b))
  | _, _ => false

theorem check_iff [DecidableEq β] :
    check p q x y f closed fs ds es ↔ Image p q x y f closed fs ds es := by
  constructor
  · unfold check
    split
    · rename_i _ _ left right
      exact fun yes => (image_iff left right).mpr (of_decide_eq_true yes)
    · simp
  · intro h
    obtain ⟨⟨_,left⟩,_,right⟩ := h.read
    simp [check,left,right,(image_iff left right).mp h]

#print axioms check_iff

variable {ws : Word}

theorem Image.comp (one : Image p q x y f closed fs ds es)
    (two : Image q r y z g closed fs es ws) :
    Image p r x z (g ∘ f) closed fs ds ws := by
  obtain ⟨i,a,left⟩ := one
  obtain ⟨j,b,right⟩ := two
  have shape : rename (j ∘ i) = (rename i).thenPlace (rename j) := by
    simp [rename,thenPlace,Placement.pool]
  refine ⟨_,a.comp b,?_⟩
  rw [shape,translate_comp a.fits,a.pool,left,Option.bind_some,right]

/-- Every image of the composite factors through *any* chosen
first lift. The second lift is allowed to act on equal copies.
Specifying its action as well would remove this freedom. -/
theorem Image.factor (h : Image p r x z (g ∘ f) closed fs ds ws)
    (l : Lift p q x y f i) :
    ∃ es, (rename i).translate .hashBag closed fs p ds = some es ∧
      Image q r y z g closed fs es ws := by
  obtain ⟨⟨as,left⟩,bs,right⟩ := h.read
  let es := (align .hashBag closed fs q).path (as.map (rename i).move)
  have action : (rename i).translate .hashBag closed fs p ds = some es := by
    rw [translate,left,Option.map_some,l.pool]
  have middle := l.fits.read_image left action
  rw [l.pool] at middle
  have perm := (image_iff left middle).mp (show Image p q x y f closed fs ds es from ⟨i,l,action⟩)
  have changed : (observations p ((g ∘ f) ∘ x) as).Perm
      (observations q (g ∘ y) (as.map (rename i).move)) := by
    simpa [observations,Function.comp_def] using perm.map (fun v => (g v.1,v.2))
  exact ⟨es,action,(image_iff middle right).mpr (changed.symm.trans ((image_iff left right).mp h))⟩

theorem compose_iff (l : Lift p q x y f i) :
    Image p r x z (g ∘ f) closed fs ds ws ↔
      ∃ es, Image p q x y f closed fs ds es ∧ Image q r y z g closed fs es ws := by
  constructor
  · intro h
    obtain ⟨es,first,second⟩ := h.factor l
    exact ⟨es,⟨i,l,first⟩,second⟩
  · rintro ⟨_,first,second⟩
    exact first.comp second

#print axioms compose_iff

/-- The possible images are exactly one orbit under exchanges of
equal target copies. A specified identity leg still acts by identity. -/
theorem orbit (h : Image p q x y f closed fs ds es) :
    Image p q x y f closed fs ds ws ↔ Image q q y y id closed fs es ws := by
  constructor
  · intro other
    obtain ⟨⟨a,src⟩,b,dst⟩ := h.read
    obtain ⟨c,last⟩ := other.read.2
    exact (image_iff dst last).mpr
      (((image_iff src dst).mp h).symm.trans ((image_iff src last).mp other))
  · exact h.comp

/-- A request to move one match on the shared bag. -/
structure Use where
  closed : Bool
  fields : List Field
  source : Word
  target : Word

def Use.follows (u : Use) (p : Pool) (i : ℕ → ℕ) :=
  (rename i).translate .hashBag u.closed u.fields p u.source = some u.target

/-- Each new match refines the labels of the same original slots.
Compare the two bags once, after all uses have been read. -/
def joint {α β : Type} [DecidableEq β] (p q : Pool)
    (x : ℕ → α) (y : ℕ → β) (f : α → β) : List Use → Bool
  | [] => decide (((positions p).map (f ∘ x)).Perm ((positions q).map y))
  | u :: us =>
    match (align .hashBag u.closed u.fields p).finish u.source,
        (align .hashBag u.closed u.fields q).finish u.target with
    | some a, some b => joint p q (mark x a) (mark y b) (Prod.map f id) us
    | _, _ => false

theorem joint_iff [DecidableEq β] (uses : List Use) :
    joint p q x y f uses ↔ ∃ i, Lift p q x y f i ∧ ∀ u ∈ uses, u.follows p i := by
  induction uses generalizing α β with
  | nil => simp only [joint,decide_eq_true_eq,← lift_iff,List.not_mem_nil,false_implies,
      implies_true,and_true]
  | cons u us ih =>
    rw [joint]
    split
    · rename_i _ _ left right
      simp only [ih,marked_iff left right,List.forall_mem_cons,and_assoc,Use.follows]
    · rename_i _ _ failed
      refine iff_of_false (by decide) ?_
      rintro ⟨i,l,all⟩
      have move : Image p q x y f u.closed u.fields u.source u.target :=
        ⟨i,l,all u List.mem_cons_self⟩
      obtain ⟨⟨a,ha⟩,b,hb⟩ := move.read
      exact failed a b ha hb

#print axioms orbit
#print axioms joint_iff

theorem pair_reads :
    let q := align .hashBag false [.member] {0,1}
    q.finish [0] = some [⟨{0},{1}⟩] ∧ q.finish [1] = some [⟨{1},{0}⟩] := by
  have p : positions {0,1} = [0,1] := by simp [positions, Finset.sort_insert]
  let q := align .hashBag false [.member] {0,1}
  have before : q.finish [0] = some [⟨{0},{1}⟩] := by
    refine positions_iff.mpr ⟨by simp [Aligns,allGroups,groups,Split.covers],?_⟩
    simp [align,atField,field,Search.cons,Search.stop,Search.listed,singles,p,points]
    decide +kernel
  have after : q.finish [1] = some [⟨{1},{0}⟩] := by
    refine positions_iff.mpr ⟨by simp [Aligns,allGroups,groups,Split.covers,Finset.pair_comm],?_⟩
    simp [align,atField,field,Search.cons,Search.stop,Search.listed,singles,p,points]
    decide +kernel
  exact ⟨before,after⟩

/-- Either source member can land on the first of two equal
copies. If both observations name the same map, they cannot both
land there. Checking each use independently loses this distinction. -/
theorem equal_copies :
    let p : Pool := {0,1}
    let tie := fun _ : ℕ => (0 : ℕ)
    let possible := check p p id tie tie false [.member]
    let ask := fun v => joint p p id tie tie
      [⟨false,[.member],[0],[0]⟩,⟨false,[.member],[1],[v]⟩]
    possible [0] [0] ∧ possible [1] [0] ∧ ask 1 ∧ ¬ ask 0 := by
  obtain ⟨before,after⟩ := pair_reads
  have p : positions {0,1} = [0,1] := by simp [positions, Finset.sort_insert]
  dsimp only
  simp only [joint_iff,check_iff,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,Use.follows]
  refine ⟨(image_iff before before).mpr ?_, (image_iff after before).mpr ?_,?_,?_⟩
  · exact .refl _
  · simp [observations,p,column]
    decide +kernel
  · refine ⟨id,⟨Set.bijOn_id _,fun _ _ => rfl⟩,translate_identity before,translate_identity after⟩
  · rintro ⟨i,l,h,g⟩
    exact (by decide : [0] ≠ [1]) ((l.fits.faithful (by decide) before after).mp (h.trans g.symm))

#print axioms equal_copies

/-- Four equal members. The first two questions divide them into
four distinguishable cells. The third uses the even diagonal at
source and the odd one at target. Every pair can be matched. -/
theorem three_uses :
    let same := fun _ : ℕ => (0 : ℕ)
    let test := joint (Finset.range 4) (Finset.range 4) same same id
    let a : Use := ⟨false,[.group],[0,0,1,1],[0,0,1,1]⟩
    let b : Use := ⟨false,[.group],[0,1,0,1],[0,1,0,1]⟩
    let c : Use := ⟨false,[.group],[0,1,1,0],[1,0,0,1]⟩
    test [a,b] ∧ test [b,c] ∧ test [a,c] ∧ ¬ test [a,b,c] := by
  simp only [joint,align,field,allGroups,groups,Search.cons,Search.followedBy,
    Search.stop,Search.finish,positions,Finset.sort_range]
  decide +kernel

#print axioms three_uses

end Bag

end Placement

namespace Search

variable {α β γ δ : Type}

/-- Move an outer address and a dependent inner address as a single
word. The inner change of positions can depend on the outer selection.
The input determines the boundary between the two without a separator. -/
theorem nested_transport {outer : Search α} {inner : α → Search β}
    {target : Search γ} {inside : γ → Search δ} (f : α → γ) (g : α → β → δ)
    (first : ∀ a, outer.admits a → target.admits (f a))
    (second : ∀ a b, outer.admits a → (inner a).admits b → (inside (f a)).admits (g a b))
    {a : α} {b : β} {ds : Word} (h : (outer.followedBy inner).finish ds = some (a,b)) :
    ∃ us vs, ds = us ++ vs ∧ outer.finish us = some a ∧ (inner a).finish vs = some b ∧
      (target.followedBy inside).finish (target.path (f a) ++ (inside (f a)).path (g a b)) =
        some (f a,g a b) := by
  obtain ⟨⟨ha,hb⟩,eq⟩ := (finish_iff ..).mp h
  refine ⟨outer.path a, (inner a).path b,eq,
    (finish_iff ..).mpr ⟨ha,rfl⟩,(finish_iff ..).mpr ⟨hb,rfl⟩,?_⟩
  exact (finish_iff ..).mpr ⟨⟨first a ha,second a b ha hb⟩,rfl⟩

#print axioms nested_transport

end Search
end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
