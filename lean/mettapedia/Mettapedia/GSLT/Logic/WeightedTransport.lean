module

public import Mettapedia.GSLT.Logic.WeightedAdequacy

/-!
# Changing the state space of a weighted observation

For arbitrary branching, a coefficient-preserving bijection of local
edge fibres transports every finite witness of a weight test. These
bijections may vary with the source state and label.

Upward-closed tests admit splitting and merging parallel contributions.
For finite branching it suffices to compare totals. At arbitrary
branching one can instead compare finite witness weights in both
directions. A locally finite coupling supplies these comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.WeightedAdequacy

universe u v w l m a b c d t

variable {X : Type u} {Y : Type v} {K : Type w} {Θ : Type t}

def Formula.map {A : Type a} {B : Type b} {L : Type l} {M : Type m}
    (atom : A → B) (label : L → M) : Formula A L Θ → Formula B M Θ
  | .top => .top
  | .atom x => .atom (atom x)
  | .conj p q => .conj (p.map atom label) (q.map atom label)
  | .neg p => .neg (p.map atom label)
  | .test k θ p => .test (label k) θ (p.map atom label)

@[simp]
lemma Formula.map_id {A : Type a} {L : Type l} (φ : Formula A L Θ) :
    φ.map id id = φ := by
  induction φ <;> simp [Formula.map, *]

namespace WeightedSpan

variable (S : WeightedSpan.{u,w,c,l,a} X K) (T : WeightedSpan.{v,w,d,m,b} Y K)

abbrev Outgoing (k : S.Label) (x : X) :=
  {e : S.span.Edge // S.label e = k ∧ S.span.source e = x}

variable [AddCommMonoid K] (passes : Θ → K → Prop)

/-- Injectivity ensures that two different edges chosen by a witness
remain two contributions, even if they lead to the same target. -/
theorem reaches_of_embedding {k : S.Label} {l : T.Label} {x : X} {y : Y}
    {U : X → Prop} {V : Y → Prop}
    (embed : S.Outgoing k x ↪ T.Outgoing l y)
    (weights : ∀ e, T.weight (embed e).val = S.weight e.val)
    (targets : ∀ e, U (S.span.target e.val) → V (T.span.target (embed e).val))
    {θ : Θ} (hit : S.Reaches passes k x U θ) : T.Reaches passes l y V θ := by
  obtain ⟨F, into, amount⟩ := hit
  let leg (e : ↥F) : S.Outgoing k x :=
    ⟨e.val, (into e.val e.property).1, (into e.val e.property).2.1⟩
  let move : ↥F ↪ T.span.Edge :=
    { toFun e := (embed (leg e)).val
      inj' := fun _ _ h => Subtype.ext (congrArg (fun z : S.Outgoing k x => z.val)
        (embed.injective (Subtype.ext h))) }
  refine ⟨F.attach.map move, ?_, ?_⟩
  · intro j mem
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp mem
    exact ⟨(embed (leg e)).property.1, (embed (leg e)).property.2,
      targets (leg e) (into e.val e.property).2.2⟩
  · have eq : ∑ i ∈ F.attach.map move, T.weight i = ∑ i ∈ F, S.weight i := by
      rw [Finset.sum_map, ← Finset.sum_attach F S.weight]
      exact Finset.sum_congr rfl fun e _ => weights (leg e)
    exact eq.symm ▸ amount

/-- Name changes for atomic observations and labels. -/
structure Relabeling (f : X → Y) where
  atom : S.Atom → T.Atom
  label : S.Label → T.Label
  observes : ∀ a x, S.observes a x ↔ T.observes (atom a) (f x)

variable {S T} {f : X → Y} (r : S.Relabeling T f)

/-- Commutation is required exactly on destinations described by the
translated formulas. Arbitrary subsets need not be observable. -/
theorem sat_iff_tests :
    (∀ (φ : Formula S.Atom S.Label Θ) x,
      S.sat passes φ x ↔ T.sat passes (φ.map r.atom r.label) (f x)) ↔
      ∀ k x (p : Formula S.Atom S.Label Θ) θ,
        let U := T.sat passes (p.map r.atom r.label)
        S.Reaches passes k x (U ∘ f) θ ↔ T.Reaches passes (r.label k) (f x) U θ := by
  constructor
  · intro all k x p θ
    have same : S.sat passes p = T.sat passes (p.map r.atom r.label) ∘ f :=
      funext fun y => propext (all p y)
    have h := all (.test k θ p) x
    rw [Formula.map, sat, sat, same] at h
    exact h
  · intro modal φ x
    induction φ generalizing x with
    | top => exact Iff.rfl
    | atom a => exact r.observes a x
    | neg _ ih => exact not_congr (ih x)
    | conj _ _ left right => exact and_congr (left x) (right x)
    | test k θ p ih =>
      have eq : S.sat passes p = T.sat passes (p.map r.atom r.label) ∘ f :=
        funext fun y => propext (ih y)
      rw [Formula.map, sat, sat, eq]
      exact modal _ _ p _

/-- Transport formulas if each modal test commutes with inverse image. -/
theorem sat_of_reaches
    (modal : ∀ k x (U : Y → Prop) θ,
      S.Reaches passes k x (U ∘ f) θ ↔ T.Reaches passes (r.label k) (f x) U θ)
    (φ : Formula S.Atom S.Label Θ) (x : X) :
    S.sat passes φ x ↔ T.sat passes (φ.map r.atom r.label) (f x) :=
  (sat_iff_tests passes r).mpr (fun k x _ θ => modal k x _ θ) φ x

/-- For arbitrary tests a bijection of the outgoing edges matching
weights and target states gives transport, with no branching bound. -/
theorem sat_of_bijection
    (move : ∀ k x, S.Outgoing k x ≃ T.Outgoing (r.label k) (f x))
    (weights : ∀ k x e, T.weight (move k x e).val = S.weight e.val)
    (targets : ∀ k x e, T.span.target (move k x e).val = f (S.span.target e.val))
    (φ : Formula S.Atom S.Label Θ) (x : X) :
    S.sat passes φ x ↔ T.sat passes (φ.map r.atom r.label) (f x) := by
  apply sat_of_reaches passes r _ φ x
  intro k y U θ
  constructor
  · refine S.reaches_of_embedding T passes (move k y).toEmbedding (weights k y) ?_
    intro e h
    exact (targets k y e).symm ▸ h
  · refine T.reaches_of_embedding S passes (move k y).symm.toEmbedding ?_ ?_
    · intro e
      simpa using (weights k y ((move k y).symm e)).symm
    · intro e h
      have eq := targets k y ((move k y).symm e)
      rw [Equiv.apply_symm_apply] at eq
      exact (congrArg U eq).mp h

/-- Equality of aggregates suffices for finite branching and monotone
tests. No matching of individual edges is then required. -/
theorem sat_of_totals (finiteS : S.EdgeFinite) (finiteT : T.EdgeFinite)
    (upward : UpwardClosed passes)
    (balance : ∀ k x (U : Y → Prop),
      S.weightInto finiteS k x (U ∘ f) = T.weightInto finiteT (r.label k) (f x) U)
    (φ : Formula S.Atom S.Label Θ) (x : X) :
    S.sat passes φ x ↔ T.sat passes (φ.map r.atom r.label) (f x) := by
  apply sat_of_reaches passes r _ φ x
  intro k y U θ
  rw [S.reaches_iff_weightInto passes finiteS upward,
    T.reaches_iff_weightInto passes finiteT upward, balance]

/-! ## Splitting and merging contributions at arbitrary branching -/

universe z

/-- Each finite selection can be matched by one of at least its weight.
The second selection can depend on the first. -/
def Dominated (S : WeightedSpan X K) (T : WeightedSpan Y K)
    (k : S.Label) (l : T.Label) (x : X) (y : Y) (U : X → Prop) (V : Y → Prop) :=
  ∀ F, S.Into k x U F → ∃ G, T.Into l y V G ∧
    NaturalLE (∑ e ∈ F, S.weight e) (∑ e ∈ G, T.weight e)

variable {k : S.Label} {j : T.Label} {x : X} {y : Y} {U : X → Prop} {V : Y → Prop}

theorem Dominated.reaches (h : S.Dominated T k j x y U V) (up : UpwardClosed passes)
    {θ : Θ} (hit : S.Reaches passes k x U θ) : T.Reaches passes j y V θ := by
  obtain ⟨F,inside,seen⟩ := hit
  obtain ⟨G,other,large⟩ := h F inside
  exact ⟨G,other,up θ _ _ seen large⟩

/-- Using all thresholds makes this condition necessary as well. -/
theorem dominated_iff :
    S.Dominated T k j x y U V ↔
      ∀ a, S.Reaches atLeastTest k x U a → T.Reaches atLeastTest j y V a :=
  ⟨fun h _ => h.reaches atLeastTest upwardClosed_atLeastTest,
   fun h F inside => h _ ⟨F,inside,naturalLE_refl _⟩⟩

theorem sat_iff_dominated :
    (∀ (φ : Formula S.Atom S.Label K) x,
      S.sat atLeastTest φ x ↔ T.sat atLeastTest (φ.map r.atom r.label) (f x)) ↔
    ∀ k x (p : Formula S.Atom S.Label K),
      let V := T.sat atLeastTest (p.map r.atom r.label)
      S.Dominated T k (r.label k) x (f x) (V ∘ f) V ∧
      T.Dominated S (r.label k) k (f x) x V (V ∘ f) := by
  rw [sat_iff_tests]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  dsimp only
  rw [dominated_iff,dominated_iff]
  exact ⟨fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩,fun h t => ⟨h.1 t,h.2 t⟩⟩

/-- A common set of contributions, projected to edges on one side.
The fibres are finite. Neither the edge set nor the contribution set
has to be finite. An edge with an empty fibre must weigh zero. -/
structure Marginal (S : WeightedSpan X K) (k : S.Label) (x : X)
    {D : Type z} (cost : D → K) (edge : D → S.span.Edge) : Prop where
  outgoing : ∀ i, S.label (edge i) = k ∧ S.span.source (edge i) = x
  partition : ∀ e, S.label e = k → S.span.source e = x →
    ∃ B : Finset D, (∀ i, i ∈ B ↔ edge i = e) ∧ (∑ i ∈ B, cost i) = S.weight e

variable {D : Type z} {cost : D → K} {p : D → S.span.Edge} {q : D → T.span.Edge}

theorem Marginal.expand (h : S.Marginal k x cost p)
    {F : Finset S.span.Edge} (into : S.Into k x U F) :
    ∃ B : Finset D, (∀ i, i ∈ B ↔ p i ∈ F) ∧ (∑ i ∈ B, cost i) = ∑ e ∈ F, S.weight e := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert e F fresh ih =>
    obtain ⟨label,source,_⟩ := into e (Finset.mem_insert_self ..)
    obtain ⟨R,one,value⟩ := h.partition e label source
    obtain ⟨B,rest,subtotal⟩ := ih (fun i a => into i (Finset.mem_insert_of_mem a))
    have separate : Disjoint R B := Finset.disjoint_left.mpr fun i a b =>
      fresh ((one i).mp a ▸ (rest i).mp b)
    refine ⟨R ∪ B,by simp [one,rest],?_⟩
    rw [Finset.sum_union separate,Finset.sum_insert fresh,value,subtotal]

/-- Pull a finite witness apart and reassemble its pieces in the
receiving fibres. Some receiving edges can include extra pieces. -/
theorem Marginal.dominated (h : S.Marginal k x cost p) (e : T.Marginal j y cost q)
    (inside : ∀ i, U (S.span.target (p i)) → V (T.span.target (q i))) :
    S.Dominated T k j x y U V := by
  classical
  intro F a
  obtain ⟨B,live,amount⟩ := h.expand a
  have good : T.Into j y V (B.image q) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(e.outgoing i).1,(e.outgoing i).2,inside i (a _ ((live i).mp hi)).2.2⟩
  obtain ⟨B',all,total⟩ := e.expand good
  have sub : B ⊆ B' := fun i hi => (all i).mpr (Finset.mem_image_of_mem q hi)
  refine ⟨_,good,?_⟩
  rw [← amount,← total]
  exact ⟨_,(Finset.sum_sdiff sub (f := cost)).symm.trans (add_comm _ _)⟩

/-- A locally finite coupling of the outgoing edges transports every
upward-closed test, even when either state has infinitely many moves. -/
theorem sat_of_coupling (up : UpwardClosed passes)
    (pieces : ∀ k x, ∃ (D : Type z) (cost : D → K) (p : D → S.span.Edge) (q : D → T.span.Edge),
      S.Marginal k x cost p ∧ T.Marginal (r.label k) (f x) cost q ∧
        ∀ i, T.span.target (q i) = f (S.span.target (p i)))
    (φ : Formula S.Atom S.Label Θ) (x : X) :
    S.sat passes φ x ↔ T.sat passes (φ.map r.atom r.label) (f x) := by
  apply sat_of_reaches passes r _ φ x
  intro k y V θ
  obtain ⟨D,cost,p,q,a,b,target⟩ := pieces k y
  have same (i : D) : (V ∘ f) (S.span.target (p i)) ↔ V (T.span.target (q i)) := by
    rw [target]
    rfl
  exact ⟨(a.dominated b fun i => (same i).mp).reaches passes up,
    (b.dominated a fun i => (same i).mpr).reaches passes up⟩

#print axioms sat_iff_dominated
#print axioms sat_of_coupling

end WeightedSpan

end Mettapedia.GSLT.WeightedAdequacy
