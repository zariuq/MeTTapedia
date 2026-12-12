module

public import Mettapedia.Logic.Relation.FiniteReachability
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max

/-! # Exact reference classes for prefix-dependent swap certificates
An edge swaps adjacent labels only if its certificate succeeds at their
actual prefix. The search uses the existing finite saturation and visits
neighbors, not all permutations in advance. Factorial bounds its fuel,
not its performance. This is a differential reference for dynamic checks,
not a replacement for the fixed-independence prefix explorer. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
open _root_.Relation
open Mettapedia.Logic.Relation (saturate saturateStep mem_saturateStep subset_saturateStep subset_saturate saturateStep_eq_of_card_le)
variable {I : Type*} [DecidableEq I]

abbrev Oracle (I : Type*) := List I → I → I → Bool

/-- Prefix is forward chronological and excludes the adjacent pair. -/
def neighbors (test : Oracle I) (pre : List I) : List I → List (List I)
  | [] => []
  | [_] => []
  | a::b::xs =>
    (if test pre a b then [b::a::xs] else []) ++
      (neighbors test (pre++[a]) (b::xs)).map (a::·)

/-- Independent relational specification of one exchange. -/
inductive Edge (test : Oracle I) : List I → List I → List I → Prop where
  | here (pre a b xs) : test pre a b = true → Edge test pre (a::b::xs) (b::a::xs)
  | next (pre a) : Edge test (pre++[a]) xs ys → Edge test pre (a::xs) (a::ys)

omit [DecidableEq I] in
theorem neighbors_exact (test : Oracle I) (pre xs ys : List I) :
    ys ∈ neighbors test pre xs ↔ Edge test pre xs ys := by
  constructor
  · induction xs generalizing pre ys with
    | nil => simp [neighbors]
    | cons a xs ih =>
      cases xs with
      | nil => simp [neighbors]
      | cons b tail =>
        rw [neighbors,List.mem_append]; rintro (top|below)
        · cases h : test pre a b <;> simp [h] at top
          subst ys; exact .here _ _ _ _ h
        · obtain ⟨y,hit,rfl⟩ := List.mem_map.mp below; exact .next _ _ (ih _ _ hit)
  · intro step; induction step with
    | here _ _ _ _ good => simp [neighbors,good]
    | @next xs ys pre a step ih =>
      cases xs with
      | nil => cases step
      | cons b rest => exact List.mem_append_right _ (List.mem_map_of_mem (f := (a::·)) ih)

omit [DecidableEq I] in
theorem Edge.perm (e : Edge test pre xs ys) : xs.Perm ys := by
  induction e with
  | here => exact .swap _ _ _
  | next _ _ _ ih => exact .cons _ ih

omit [DecidableEq I] in
theorem Edge.reverse_of (sym : ∀ pre a b, test pre a b = test pre b a) (e : Edge test pre xs ys) :
    Edge test pre ys xs := by
  induction e with
  | here pre a b xs good => exact .here _ _ _ _ ((sym pre b a).trans good)
  | next _ _ _ ih => exact .next _ _ ih

omit [DecidableEq I] in
theorem Edge.suffix (e : Edge test pre xs ys) (rest : List I) : Edge test pre (xs++rest) (ys++rest) := by
  induction e with
  | here _ _ _ _ ok => exact .here _ _ _ _ ok
  | next _ _ _ ih => exact .next _ _ ih

abbrev Reach (test : Oracle I) := ReflTransGen (Edge test [])

private theorem closed_at {A : Type*} [DecidableEq A] (next : A → Finset A) (u : Finset A)
    (closed : ∀ a ∈ u, next a ⊆ u) (n : Nat) (s : Finset A) (sub : s ⊆ u) (bound : u.card ≤ n+s.card) :
    saturateStep next (saturate next n s) = saturate next n s := by
  have within {t : Finset A} (in_ : t ⊆ u) : saturateStep next t ⊆ u := by
    intro b hb
    rcases mem_saturateStep.mp hb with hs|⟨a,ma,e⟩
    · exact in_ hs
    · exact closed a (in_ ma) e
  induction n generalizing s with
  | zero =>
    change saturateStep next s = s
    apply saturateStep_eq_of_card_le
    exact (Finset.card_le_card (within sub)).trans (by simpa using bound)
  | succ n ih =>
    rw [saturate]; split
    · exact saturateStep_eq_of_card_le ‹_›
    · exact ih _ (within sub) (by omega)

def orbit (test : Oracle I) (w : List I) :=
  saturate (fun x => (neighbors test [] x).toFinset) w.length.factorial {w}

theorem orbit_exact (test : Oracle I) (w v : List I) : v ∈ orbit test w ↔ Reach test w v := by
  let next := fun x => (neighbors test [] x).toFinset
  let universe_ := w.permutations.toFinset
  have step {a b} : b ∈ next a ↔ Edge test [] a b := by simp [next,neighbors_exact]
  have seed : ({w} : Finset _) ⊆ universe_ := by simp [universe_,List.mem_permutations]
  have keep : ∀ a ∈ universe_, next a ⊆ universe_ := by
    intro a ia b hit
    have old := List.mem_permutations.mp (List.mem_toFinset.mp ia)
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((step.mp hit).perm.symm.trans old))
  constructor
  · classical
    let region := universe_.filter (Reach test w)
    have rs : ({w} : Finset _) ⊆ region := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
      ⟨seed (Finset.mem_singleton_self _),.refl⟩)
    have closed : ∀ a ∈ region, next a ⊆ region := by
      intro a ia b e
      obtain ⟨in_,path⟩ := Finset.mem_filter.mp ia
      exact Finset.mem_filter.mpr ⟨keep a in_ e,path.tail (step.mp e)⟩
    intro h; exact (Finset.mem_filter.mp (Mettapedia.Logic.Relation.saturate_subset_of_closed closed _ _ rs h)).2
  · intro path
    have bound : universe_.card ≤ w.length.factorial := (List.toFinset_card_le ..).trans_eq (List.length_permutations w)
    have done_ := closed_at next universe_ keep w.length.factorial {w} seed (by omega)
    induction path with
    | refl => exact subset_saturate _ _ (Finset.mem_singleton_self _)
    | tail _ edge ih => change _ ∈ saturate next _ _; rw [← done_]; exact mem_saturateStep.mpr (.inr ⟨_,ih,step.mpr edge⟩)

theorem reaches_symm (sym : ∀ p a b, test p a b = test p b a) (go : Reach test u v) : Reach test v u := by
  induction go with
  | refl => exact .refl
  | tail _ edge ih => exact .head (edge.reverse_of sym) ih

omit [DecidableEq I] in
theorem reach_suffix (go : Reach test u v) (tail : List I) : Reach test (u++tail) (v++tail) :=
  go.lift (· ++ tail) fun _ _ e => e.suffix tail

theorem orbit_eq_iff {test : Oracle I} (sym : ∀ p a b, test p a b = test p b a) (w v : List I) :
    orbit test w = orbit test v ↔ Reach test w v := by
  constructor
  · intro eq
    apply (orbit_exact ..).mp
    rw [eq]; exact (orbit_exact ..).mpr .refl
  · intro path; ext z; simp only [orbit_exact]
    exact ⟨fun h => (reaches_symm sym path).trans h,fun h => path.trans h⟩

def representative [LinearOrder I] (test : Oracle I) (w : List I) :=
  (orbit test w).min' ⟨w,(orbit_exact ..).mpr .refl⟩

theorem representative_exact [LinearOrder I] {test : Oracle I} (sym : ∀ p a b, test p a b = test p b a)
    (w v : List I) : representative test w = representative test v ↔ Reach test w v := by
  have member (u : List I) : Reach test u (representative test u) :=
    (orbit_exact ..).mp (Finset.min'_mem ..)
  constructor
  · intro eq; exact (member w).trans (reaches_symm sym (eq ▸ member v))
  · intro path
    have same := (orbit_eq_iff sym w v).mpr path
    unfold representative; simp [same]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
