module

public import Mettapedia.Machines.RationalTermGraphOrder

/-! # Stored comparison directly on shared, ordered term graphs
A graph may contain different presentations of the same logical
variable, or a leaf that never compares equal. The observation here is
literal comparison of unfoldings; it is not graph isomorphism, mutable
allocation identity, or a new rewrite rule for cyclic terms. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialGraphComparison
open Mettapedia.Machines.RationalTermGraph
variable {A B L K : Type}

def Layer (key : L → Option K) (g : Graph A L) (h : Graph B L) (R : A → B → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → (∃ k, key (g.label x) = some k ∧ key (h.label y) = some k) ∧
    List.Forall₂ R (g.children x) (h.children y)

def Related (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) : Prop :=
  ∃ R, Layer key g h R ∧ R a b

def tag (side : Bool) (x : Option K) : Bool ⊕ K := match x with | none => .inl side | some k => .inr k

theorem tagged_iff (a b : Option K) :
    tag false a = tag true b ↔ ∃ k, a = some k ∧ b = some k := by
  cases a <;> cases b <;> simp [tag,eq_comm]

/-- Reuse an ordinary graph comparator without accidentally making two
undefined leaves equal. Unavailability uses different private tags on the
two sides, not magic user-constructible labels. -/
theorem tagged_graphs (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    Related key g h a b ↔ Bisimilar (g.mapLabel (tag false ∘ key)) (h.mapLabel (tag true ∘ key)) a b := by
  constructor
  · rintro ⟨R,layer,root⟩; refine ⟨R,?_,root⟩
    intro x y member
    exact ⟨(tagged_iff ..).mpr (layer member).1,(layer member).2⟩
  · rintro ⟨R,bisim,root⟩; refine ⟨R,?_,root⟩
    intro x y member
    exact ⟨(tagged_iff ..).mp (bisim member).1,(bisim member).2⟩

private theorem next_right {R : A → B → Prop} {xs ys} (align : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction align with
  | nil => simp
  | cons link _ ih =>
    intro x m; rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,.head _,link⟩
    · obtain ⟨y,mem,h⟩ := ih x m
      exact ⟨y,.tail _ mem,h⟩

def TotalAt (key : L → Option K) (g : Graph A L) (a : A) : Prop :=
  ∀ z, Order.Traversal.Reachable g.children a z → (key (g.label z)).isSome

theorem comparable_left {key : L → Option K} {g : Graph A L} {h : Graph B L} {a b}
    (rel : Related key g h a b) : TotalAt key g a := by
  obtain ⟨R,layer,root⟩ := rel
  intro z reached
  have there : ∃ y, R z y := by
    induction reached with
    | refl => exact ⟨b,root⟩
    | tail _ edge ih =>
      obtain ⟨y,prev⟩ := ih
      obtain ⟨next,_,pair⟩ := next_right (layer prev).2 _ edge
      exact ⟨next,pair⟩
  obtain ⟨_,match_⟩ := there
  obtain ⟨k,ok,_⟩ := (layer match_).1
  simp [ok]

theorem self_exact (key : L → Option K) (g : Graph A L) (a : A) :
    Related key g g a a ↔ TotalAt key g a := by
  refine ⟨comparable_left,?_⟩
  intro total
  refine ⟨fun x y => Order.Traversal.Reachable g.children a x ∧ x = y,?_,.refl,rfl⟩
  intro x y h; obtain ⟨reached,rfl⟩ := h
  obtain ⟨k,present⟩ := Option.isSome_iff_exists.mp (total x reached)
  exact ⟨⟨k,present,present⟩,List.forall₂_same.mpr (fun z edge => ⟨reached.tail edge,rfl⟩)⟩

variable [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq K]

/-- The existing finite product decision can compare before unfolding, even
with back-edges. An inconclusive depth cutoff does not certify equality. -/
def compareGraphs (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :=
  decide ((a,b) ∉ Order.unequalPairs (g.mapLabel (tag false ∘ key)) (h.mapLabel (tag true ∘ key)))

theorem compare_exact (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    compareGraphs key g h a b = true ↔ Related key g h a b := by
  rw [compareGraphs,decide_eq_true_eq,Order.unmarked_iff_bisimilar,← tagged_graphs]

/-- Testing only the left handle against itself needs one graph traversal,
not the graph product. Each reachable node appears once in its worklist,
independently of how many paths or loops lead there. -/
def selfCheck (key : L → Option K) (g : Graph A L) (a : A) :=
  (Order.Traversal.fromRoot g.children a).queue.all fun n => (key (g.label n)).isSome

omit [DecidableEq K] in
theorem selfCheck_exact (key : L → Option K) (g : Graph A L) (a : A) :
    selfCheck key g a = true ↔ Related key g g a a := by
  simp only [selfCheck,List.all_eq_true,Order.Traversal.fromRoot_mem_iff_reachable,self_exact,TotalAt]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialGraphComparison
