module

public import Mettapedia.GSLT.Compilation.Correctness.PlacesOfScopedRules

/-!
# Places in bags

The members of a bag have no order.  So a program with bags takes its steps in any order: members may change places before
a rule is applied, and afterwards (`Modulo (Same Bag)`).  A bag with `n` members is a constructor with `n` parts here, one
constructor for each number, and a rule for bags of every size is a rule for each size.

The search over labels and holes forgets this order too: it has a bag of labels, and a rest in which members may change
places.  **It still does exactly what the program does** (`step_view_in_any_order_iff`, `goal_reached_in_any_order_iff`), if

* no bag is a place itself, and steps get to all members of a bag or to none of them;
* what the rules can ask about the parts of a place does not depend on an order in there.

`ScopedRules.Reads.goal_reached_in_bags_iff` says this for rules as they are written, with sorts and binders: a goal is found
after `n` steps exactly if the program reaches it in `n` steps, up to the order in bags and to labels of places that have
changed over.  Whether two members of one bag have the labels `a, b` or `b, a` is then the same thing twice.

* `Examples.party_reads`, `Examples.whichever_is_finished`: jobs in crowds of any size, each below a name of its own.
* A rule that starts at the bag itself, such as a worker who takes a tool, keeps the members in it from being places here.
  How such members can be counted is said in `AlikePlaces.sharing_lifts`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.AlikePlaces

open Relation (ReflTransGen)

universe u v

variable {C : Type u} {ar : C → ℕ} {Lab : C → Type v} {Bag : C → Prop}

/-- A law that is an equality already is applied once. -/
theorem modulo_iff {α : Type*} {same step : α → α → Prop} (refl : ∀ t, same t t) (trans : ∀ {t u v}, same t u → same u v → same t v)
    {t u : α} : Modulo same step t u ↔ ∃ t₁ u₁, same t t₁ ∧ step t₁ u₁ ∧ same u₁ u := by
  have once {t u : α} (path : ReflTransGen same t u) : same t u := by
    induction path with
    | refl => exact refl t
    | tail _ last ih => exact trans ih last
  exact ⟨fun ⟨t₁, u₁, before, step, after⟩ => ⟨t₁, u₁, once before, step, once after⟩,
    fun ⟨t₁, u₁, before, step, after⟩ => ⟨t₁, u₁, .single before, step, .single after⟩⟩

theorem Same.to_holey {t u : Term ar Lab} (same : Same Bag t u) : Same Bag t.holey u.holey := by
  induction same with
  | node σ fine _ ih => exact .node σ fine ih

/-- A term without holes stays one if members change places. -/
theorem Same.of_holey {t : Term ar Lab} {s : Holey ar Lab} (same : Same Bag t.holey s) : ∃ u, Same Bag t u ∧ u.holey = s := by
  induction t generalizing s with
  | node c h f ih =>
    rw [Term.holey] at same
    cases same with
    | @node _ _ _ g σ fine each =>
      choose u own is using fun i => ih i (each i)
      refine ⟨.node c h fun j => u (σ⁻¹ j), .node σ fine fun i => by simpa using own i, ?_⟩
      rw [Term.holey]
      exact congrArg _ (funext fun j => by rw [is]; simp)

namespace Program.Reading

variable {P : Program ar Lab} {R : P.Reading} {Q : Program ar fun c => Option (Lab c)}

/-- The members of some constructors have no order, and nothing in the reading depends on one. -/
structure Orderless (R : P.Reading) (Bag : C → Prop) : Prop where
  bag : ∀ {c : C}, Bag c → ¬ R.place c
  through_iff : ∀ {c : C} {h : Lab c} (i j : Fin (ar c)), Bag c → (P.through c h i ↔ P.through c h j)
  alike : ∀ {c : C} {x y : Fin (ar c) → Holey ar Lab}, R.place c → (∀ i, Same Bag (x i) (y i)) → R.fits c x →
    R.fits c y ∧ R.look c x = R.look c y

/-- A bag of labels with the rest of the term, up to the order of members in the rest. -/
def SameView (Bag : C → Prop) (X Y : Multiset R.Entry × Holey ar Lab) : Prop := X.1 = Y.1 ∧ Same Bag X.2 Y.2

theorem SameView.refl (X : Multiset R.Entry × Holey ar Lab) : SameView Bag X X := ⟨rfl, Same.refl _⟩

theorem SameView.symm {X Y : Multiset R.Entry × Holey ar Lab} (same : SameView Bag X Y) : SameView Bag Y X := ⟨same.1.symm, same.2.symm⟩

theorem SameView.trans {X Y Z : Multiset R.Entry × Holey ar Lab} (one : SameView Bag X Y) (two : SameView Bag Y Z) : SameView Bag X Z :=
  ⟨one.1.trans two.1, one.2.trans two.2⟩

private theorem flag_eq (o : R.Orderless Bag) {c : C} {h : Lab c} {σ : Equiv.Perm (Fin (ar c))} (fine : Bag c ∨ σ = 1) (free : Prop)
    (i : Fin (ar c)) : (free ∧ ¬ R.starts c h ∧ P.through c h (σ i)) = (free ∧ ¬ R.starts c h ∧ P.through c h i) := by
  rcases fine with bag | rfl
  · rw [propext (o.through_iff (h := h) (σ i) i bag)]
  · rfl

/-- **Terms that differ in the order of members look the same**, up to this order. -/
theorem strip_same (o : R.Orderless Bag) {s s' : Holey ar Lab} (same : Same Bag s s') :
    ∀ free : Prop, SameView Bag (R.strip s free) (R.strip s' free) := by
  classical
  induction same with
  | @node c h f g σ fine each ih =>
    intro free
    cases h with
    | none =>
      rw [strip, strip]
      exact ⟨rfl, .node σ fine each⟩
    | some h =>
      by_cases place : R.place c
      · obtain rfl : σ = 1 := fine.resolve_left fun bag => o.bag bag place
        have fits : R.fits c f ↔ R.fits c g := ⟨fun yes => (o.alike place each yes).1, fun yes => (o.alike place (fun i => (each i).symm) yes).1⟩
        by_cases there : free ∧ R.place c ∧ R.fits c f
        · rw [strip, strip, ite_eq_left there, ite_eq_left ⟨there.1, place, fits.mp there.2.2⟩, (o.alike place each there.2.2).2]
          exact ⟨rfl, .node 1 (.inr rfl) each⟩
        · rw [strip, strip, ite_eq_right there, ite_eq_right fun both => there ⟨both.1, place, fits.mpr both.2.2⟩]
          refine ⟨?_, .node 1 (.inr rfl) fun i => (ih i _).2⟩
          dsimp only
          exact Finset.sum_congr rfl fun i _ => (ih i (free ∧ ¬ R.starts c h ∧ P.through c h i)).1
      · rw [strip, strip, ite_eq_right fun both => place both.2.1, ite_eq_right fun both => place both.2.1]
        refine ⟨?_, .node σ fine fun i => ?_⟩
        · dsimp only
          refine Eq.trans (Finset.sum_congr rfl fun i _ => (ih i (free ∧ ¬ R.starts c h ∧ P.through c h i)).1) ?_
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp σ fun j => (R.strip (g j) (free ∧ ¬ R.starts c h ∧ P.through c h j)).1)
          rw [flag_eq o fine]
        · rw [flag_eq o fine]
          exact (ih i _).2

/-- **Whatever order the rest is brought into, some order of the term looks like this.** -/
theorem exists_of_strip_same (o : R.Orderless Bag) : ∀ (s : Holey ar Lab) (free : Prop) {s'' : Holey ar Lab}, Same Bag (R.strip s free).2 s'' →
    ∃ s', Same Bag s s' ∧ R.strip s' free = ((R.strip s free).1, s'')
  | .node c none parts, free, s'', same => by
      rw [strip] at same ⊢
      cases same with
      | node σ fine each => exact ⟨_, .node σ fine each, by rw [strip]⟩
  | .node c (some h) parts, free, s'', same => by
      classical
      by_cases there : free ∧ R.place c ∧ R.fits c parts
      · rw [strip, ite_eq_left there] at same ⊢
        cases same with
        | @node _ _ _ g σ fine each =>
          obtain rfl : σ = 1 := fine.resolve_left fun bag => o.bag bag there.2.1
          have seen : R.fits c g ∧ R.look c parts = R.look c g := o.alike there.2.1 (fun i => each i) there.2.2
          exact ⟨.node c (some h) g, .node 1 (.inr rfl) each, by rw [strip, ite_eq_left ⟨there.1, there.2.1, seen.1⟩, seen.2]⟩
      · rw [strip, ite_eq_right there] at same ⊢
        cases same with
        | @node _ _ _ g σ fine each =>
          choose w own is using fun i => exists_of_strip_same o (parts i) _ (each i)
          refine ⟨.node c (some h) fun j => w (σ⁻¹ j), .node σ fine fun i => by simpa using own i, ?_⟩
          have still : ¬ (free ∧ R.place c ∧ R.fits c fun j => w (σ⁻¹ j)) := by
            rintro ⟨yes, place, fits⟩
            obtain rfl : σ = 1 := fine.resolve_left fun bag => o.bag bag place
            exact there ⟨yes, place, (o.alike place (fun i => (own i).symm) (by simpa using fits)).1⟩
          have each' (j : Fin (ar c)) : R.strip (w (σ⁻¹ j)) (free ∧ ¬ R.starts c h ∧ P.through c h j) =
              ((R.strip (parts (σ⁻¹ j)) (free ∧ ¬ R.starts c h ∧ P.through c h (σ⁻¹ j))).1, g j) := by
            have back : σ (σ⁻¹ j) = j := by simp
            have flag := flag_eq o (h := h) fine free (σ⁻¹ j)
            have := is (σ⁻¹ j)
            rw [back] at flag this
            rw [flag, this]
          rw [strip, ite_eq_right still]
          simp only [each']
          refine congrArg₂ Prod.mk ?_ rfl
          exact Equiv.sum_comp σ⁻¹ fun i => (R.strip (parts i) (free ∧ ¬ R.starts c h ∧ P.through c h i)).1

theorem view_same (o : R.Orderless Bag) {t u : Term ar Lab} (same : Same Bag t u) : SameView Bag (R.view t) (R.view u) :=
  strip_same o same.to_holey True

theorem exists_of_view_same (o : R.Orderless Bag) {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab} (same : SameView Bag (R.view t) X) :
    ∃ u, Same Bag t u ∧ R.view u = X := by
  obtain ⟨s', own, is⟩ := exists_of_strip_same o t.holey True same.2
  obtain ⟨u, order, rfl⟩ := own.of_holey
  exact ⟨u, order, is.trans (Prod.ext same.1 rfl)⟩

/-- **The program for the bag of labels does what the program does, in any order of members.** -/
theorem step_view_in_any_order_iff (goes : R.Goes Q) (o : R.Orderless Bag) {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab} :
    Modulo (SameView Bag) (R.Step Q) (R.view t) X ↔ ∃ u, Modulo (Same Bag) P.Step t u ∧ X = R.view u := by
  rw [modulo_iff SameView.refl SameView.trans]
  simp only [modulo_iff (same := Same Bag) Same.refl Same.trans]
  constructor
  · rintro ⟨X₁, Y₁, before, step, after⟩
    obtain ⟨t₁, order, rfl⟩ := exists_of_view_same o before
    obtain ⟨u₁, own, rfl⟩ := (step_view_iff goes).mp step
    obtain ⟨u, order', rfl⟩ := exists_of_view_same o after
    exact ⟨u, ⟨t₁, u₁, order, own, order'⟩, rfl⟩
  · rintro ⟨u, ⟨t₁, u₁, order, step, order'⟩, rfl⟩
    exact ⟨_, _, view_same o order, (step_view_iff goes).mpr ⟨u₁, step, rfl⟩, view_same o order'⟩

/-- The same for runs, with the same number of steps. -/
theorem runs_view_in_any_order_iff (goes : R.Goes Q) (o : R.Orderless Bag) {n : ℕ} {t : Term ar Lab} {X : Multiset R.Entry × Holey ar Lab} :
    Runs (Modulo (SameView Bag) (R.Step Q)) n (R.view t) X ↔ ∃ u, Runs (Modulo (Same Bag) P.Step) n t u ∧ X = R.view u := by
  constructor
  · intro run
    generalize same : R.view t = Y at run
    induction run generalizing t with
    | refl => exact ⟨t, .refl t, same.symm⟩
    | head first _ ih =>
      subst same
      obtain ⟨v, step, rfl⟩ := (step_view_in_any_order_iff goes o).mp first
      obtain ⟨u, run, same⟩ := ih rfl
      exact ⟨u, .head step run, same⟩
  · rintro ⟨u, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | head first _ ih => exact .head ((step_view_in_any_order_iff goes o).mpr ⟨_, first, rfl⟩) ih

/-- **The search finds a goal exactly if the program reaches it**, in the same number of steps, up to the order of members and to
labels that have changed over between places that are alike. -/
theorem goal_reached_in_any_order_iff (goes : R.Goes Q) (o : R.Orderless Bag) {n : ℕ} {t goal : Term ar Lab} :
    (∃ X, Runs (Modulo (SameView Bag) (R.Step Q)) n (R.view t) X ∧ SameView Bag X (R.view goal)) ↔
      ∃ u, Runs (Modulo (Same Bag) P.Step) n t u ∧ ∃ v, Same Bag u v ∧ ReflTransGen R.Swap v goal := by
  constructor
  · rintro ⟨X, run, same⟩
    obtain ⟨u, own, rfl⟩ := (runs_view_in_any_order_iff goes o).mp run
    obtain ⟨v, order, is⟩ := exists_of_view_same o same
    exact ⟨u, own, v, order, view_eq_iff.mp is⟩
  · rintro ⟨u, run, v, order, swaps⟩
    exact ⟨_, (runs_view_in_any_order_iff goes o).mpr ⟨u, run, rfl⟩, (view_same o order).trans (view_eq_iff.mpr swaps ▸ SameView.refl _)⟩

end Program.Reading

/-! ## Rules as they are written -/

namespace ScopedRules

open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity withMetas renameArgs)

variable {S : Signature}

namespace Groups

variable (G : Groups S) {Bag : ∀ {s : S.Srt}, S.Op s → Prop}

/-- The nodes of a tree that are bags. -/
def bags (Bag : ∀ {s : S.Srt}, S.Op s → Prop) : G.Con → Prop
  | .inr ⟨_, _, .inl o⟩ => Bag o
  | _ => False

/-- The same term but for the order of the members of bags. -/
def SameMembers (Bag : ∀ {s : S.Srt}, S.Op s → Prop) {Γ : Ctx S} {s : S.Srt} (t u : Scoped S Γ s) : Prop :=
  Same (G.bags Bag) (G.tree t) (G.tree u)

/-- What this says of an operation that is in no group: the parts of the one are those of the other, in some order if it is a
bag, and otherwise in the same order. -/
theorem sameMembers_op_iff {Γ : Ctx S} {s : S.Srt} {o : S.Op s} (none : G.group o = none) {args args' : Args S (S.arity o) Γ} :
    G.SameMembers Bag (.op o args) (.op o args') ↔
      ∃ σ : Equiv.Perm (Fin (S.arity o).length), (Bag o ∨ σ = 1) ∧ ∀ i, Same (G.bags Bag) (G.trees args i) (G.trees args' (σ i)) := by
  rw [SameMembers, tree, tree, G.node_none _ none, G.node_none _ none]
  constructor
  · intro same
    cases same with
    | node σ fine each => exact ⟨σ, fine, each⟩
  · rintro ⟨σ, fine, each⟩
    exact .node σ fine each

/-- Trees of the right sorts are the parts of something. -/
theorem exists_args : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (V : Fin as.length → G.Tree) →
    (∀ i, ∃ t : Scoped S ((as.get i).1 ++ Γ) (as.get i).2, G.tree t = V i) → ∃ args : Args S as Γ, G.trees args = V
  | [], _, _, _ => ⟨.nil, funext fun i => i.elim0⟩
  | _ :: as, _, V, all => by
      obtain ⟨t, first⟩ := all ⟨0, Nat.succ_pos _⟩
      obtain ⟨rest, others⟩ := exists_args (as := as) (fun i => V i.succ) fun i => all i.succ
      refine ⟨.cons t rest, funext fun i => ?_⟩
      rw [trees]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact first
      · rw [Fin.cons_succ, others]

mutual
/-- If members of a bag change places, the tree is still one of a term, provided that all members of a bag have one sort. -/
theorem exists_tree_of_same (ports : ∀ {s : S.Srt} {o : S.Op s}, Bag o → ∀ i j, (S.arity o).get i = (S.arity o).get j) :
    {Γ : Ctx S} → {s : S.Srt} → (t : Scoped S Γ s) → {U : G.Tree} → Same (G.bags Bag) (G.tree t) U → ∃ u : Scoped S Γ s, G.tree u = U
  | _, _, .var v, U, same => by
      rw [tree] at same
      cases same with
      | node σ fine each =>
        refine ⟨.var v, ?_⟩
        rw [tree]
        exact congrArg _ (funext fun i => i.elim0)
  | Γ, _, .op o args, U, same => by
      rw [tree] at same
      cases own : G.group o with
      | none =>
        rw [G.node_none _ own] at same
        cases same with
        | @node _ _ _ g σ fine each =>
          have part (j : Fin (S.arity o).length) : ∃ t : Scoped S (((S.arity o).get j).1 ++ Γ) ((S.arity o).get j).2, G.tree t = g j := by
            have there := exists_trees_of_same ports args (σ⁻¹ j) (each (σ⁻¹ j))
            have back : σ (σ⁻¹ j) = j := by simp
            have sorts : (S.arity o).get (σ⁻¹ j) = (S.arity o).get j := by
              rcases fine with bag | rfl
              · exact ports bag _ _
              · simp
            rwa [back, sorts] at there
          obtain ⟨args', is⟩ := G.exists_args g part
          exact ⟨.op o args', by rw [tree, G.node_none _ own, is]⟩
      | some k =>
        rw [G.node_some _ own] at same
        cases same with
        | @node _ _ _ g σ fine each =>
          obtain rfl : σ = 1 := fine.resolve_left id
          have size : (S.arity o).length = (G.arity k).length := congrArg List.length (G.arity_eq own)
          obtain ⟨args', is⟩ := G.exists_args (as := S.arity o) (Γ := Γ) (fun j => g (j.cast size)) fun j =>
            exists_trees_of_same ports args j (each (j.cast size))
          refine ⟨.op o args', ?_⟩
          rw [tree, G.node_some _ own, is]
          exact congrArg _ (funext fun i => rfl)

theorem exists_trees_of_same (ports : ∀ {s : S.Srt} {o : S.Op s}, Bag o → ∀ i j, (S.arity o).get i = (S.arity o).get j) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → (args : Args S as Γ) → (i : Fin as.length) → {V : G.Tree} →
      Same (G.bags Bag) (G.trees args i) V → ∃ u : Scoped S ((as.get i).1 ++ Γ) (as.get i).2, G.tree u = V
  | _ :: _, _, .cons t _, ⟨0, _⟩, _, same => exists_tree_of_same ports t same
  | _ :: _, _, .cons _ rest, ⟨i + 1, h⟩, _, same => exists_trees_of_same ports rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ same
end

end Groups

variable {R : Rules S} {G : Groups S} {seen : G.K → Prop} {Bag : ∀ {s : S.Srt}, S.Op s → Prop}

/-- Some operations are bags.  They are in no group, all members of a bag have the same sort, and steps get to all of them or to
none.  Where conditions ask about the parts of a place, there is no bag in these parts whose order could be changed. -/
structure Orderless (R : Rules S) (G : Groups S) (seen : G.K → Prop) (Bag : ∀ {s : S.Srt}, S.Op s → Prop) : Prop where
  alone : ∀ {s : S.Srt} {o : S.Op s}, Bag o → G.group o = none
  ports : ∀ {s : S.Srt} {o : S.Op s}, Bag o → ∀ i j, (S.arity o).get i = (S.arity o).get j
  through_iff : ∀ {s : S.Srt} {o : S.Op s}, Bag o → ∀ i j : Fin (S.arity o).length, R.through o i ↔ R.through o j
  settled : ∀ k, seen k → ∀ {Γ : Ctx S} (g g' : Args S (G.arity k) Γ), (∀ i, Same (G.bags Bag) (G.trees g i) (G.trees g' i)) → g = g'

theorem Reads.orderless (reads : Reads R G seen) (o : Orderless R G seen Bag) : reads.reading.Orderless (G.bags Bag) where
  bag := by
    rintro (k | c) bag place
    · exact bag
    · exact place
  through_iff := by
    rintro (k | ⟨Γ, s, op | v⟩) h i j bag
    · exact bag.elim
    · exact o.through_iff bag i j
    · exact bag.elim
  alike := by
    rintro (k | c) x y place same fits
    · by_cases look : seen k
      · obtain ⟨c, Δ, rfl⟩ : (closedParts G k x).Nonempty := fits look
        choose u order is using fun i => (same i).of_holey
        choose t own using fun i => G.exists_trees_of_same o.ports _ i (order i)
        obtain ⟨g, trees⟩ := G.exists_args u fun i => ⟨t i, own i⟩
        have equal : renameArgs (fromNothing Δ) c = g := o.settled k look _ g fun i => by rw [trees]; exact order i
        have : y = fun i => (G.trees (renameArgs (fromNothing Δ) c) i).holey := funext fun i => by rw [← is, equal, trees]
        rw [this]
        exact ⟨fits, rfl⟩
      · exact ⟨fun yes => absurd yes look, Set.ext fun c => ⟨fun yes => absurd yes.1 look, fun yes => absurd yes.1 look⟩⟩
    · exact place.elim

/-- **The program on trees does what the program does**, in any order of members. -/
theorem Reads.runs_tree_in_any_order_iff (reads : Reads R G seen) (o : Orderless R G seen Bag) {n : ℕ} {Γ : Ctx S} {s : S.Srt}
    {t : Scoped S Γ s} {U : G.Tree} : Runs (Modulo (Same (G.bags Bag)) (onTrees R G seen).Step) n (G.tree t) U ↔
      ∃ u, Runs (Modulo (G.SameMembers Bag) (Step R)) n t u ∧ U = G.tree u := by
  have one {t : Scoped S Γ s} {U : G.Tree} : Modulo (Same (G.bags Bag)) (onTrees R G seen).Step (G.tree t) U ↔
      ∃ u, Modulo (G.SameMembers Bag) (Step R) t u ∧ U = G.tree u := by
    simp only [modulo_iff (same := Same (G.bags Bag)) Same.refl Same.trans,
      modulo_iff (same := G.SameMembers Bag (Γ := Γ) (s := s)) (fun _ => Same.refl _) Same.trans]
    constructor
    · rintro ⟨T₁, U₁, before, step, after⟩
      obtain ⟨t₁, rfl⟩ := G.exists_tree_of_same o.ports t before
      obtain ⟨u₁, own, rfl⟩ := (reads.step_tree_iff t₁).mp step
      obtain ⟨u, rfl⟩ := G.exists_tree_of_same o.ports u₁ after
      exact ⟨u, ⟨t₁, u₁, before, own, after⟩, rfl⟩
    · rintro ⟨u, ⟨t₁, u₁, before, step, after⟩, rfl⟩
      exact ⟨_, _, before, (reads.step_tree_iff t₁).mpr ⟨u₁, step, rfl⟩, after⟩
  constructor
  · intro run
    generalize same : G.tree t = T at run
    induction run generalizing t with
    | refl => exact ⟨t, .refl t, same.symm⟩
    | head first _ ih =>
      subst same
      obtain ⟨v, step, rfl⟩ := one.mp first
      obtain ⟨u, run, same⟩ := ih rfl
      exact ⟨u, .head step run, same⟩
  · rintro ⟨u, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | head first _ ih => exact .head (one.mpr ⟨_, first, rfl⟩) ih

/-- **The search over labels and holes is right for programs with bags as well.**  A goal is found after `n` steps exactly if
the program itself, with its sorts and binders and with members that have no order, reaches in `n` steps a term that is the goal,
up to the order of members and to labels of places that have changed over. -/
theorem Reads.goal_reached_in_bags_iff (reads : Reads R G seen) (o : Orderless R G seen Bag) {Q : Program G.ar fun c => Option (G.Lab c)}
    (goes : reads.reading.Goes Q) {n : ℕ} {Γ : Ctx S} {s : S.Srt} {t goal : Scoped S Γ s} :
    (∃ X, Runs (Modulo (Program.Reading.SameView (G.bags Bag)) (reads.reading.Step Q)) n (reads.reading.view (G.tree t)) X ∧
        Program.Reading.SameView (G.bags Bag) X (reads.reading.view (G.tree goal))) ↔
      ∃ u, Runs (Modulo (G.SameMembers Bag) (Step R)) n t u ∧
        ∃ v, G.SameMembers Bag u v ∧ ReflTransGen reads.reading.Swap (G.tree v) (G.tree goal) := by
  rw [Program.Reading.goal_reached_in_any_order_iff goes (reads.orderless o)]
  constructor
  · rintro ⟨U, run, V, order, swaps⟩
    obtain ⟨u, own, rfl⟩ := (reads.runs_tree_in_any_order_iff o).mp run
    obtain ⟨v, rfl⟩ := G.exists_tree_of_same o.ports u order
    exact ⟨u, own, v, order, swaps⟩
  · rintro ⟨u, run, v, order, swaps⟩
    exact ⟨_, (reads.runs_tree_in_any_order_iff o).mpr ⟨u, run, rfl⟩, _, order, swaps⟩

/-! ## Crowds of any size -/

namespace Examples

/-- A job on a name, open or done, a crowd of any number of things, and a new name for something. -/
inductive Many : Unit → Type
  | job : Many ()
  | done : Many ()
  | crowd : ℕ → Many ()
  | new : Many ()

@[reducible] def crowds : Signature where
  Srt := Unit
  Op := Many
  arity
    | .job | .done => [([], ())]
    | .crowd n => List.replicate n ([], ())
    | .new => [([()], ())]

abbrev thing : List (MetaArity crowds) := [([], ())]

/-- `(job $x) ~> (done $x)`. -/
@[reducible] def finish : Rule crowds where
  metas := thing
  sort := ()
  left := .op (S := withMetas crowds thing) (.inl .job) (.cons (S := withMetas crowds thing) (slot thing (0 : Fin 1)) .nil)
  right := .op (S := withMetas crowds thing) (.inl .done) (.cons (S := withMetas crowds thing) (slot thing (0 : Fin 1)) .nil)
  asks _ := False
  holds _ _ := True
  holds_closed _ _ := Iff.rfl

/-- Jobs are done, in a crowd and below a new name. -/
def party : Rules crowds where
  rule r := r = finish
  through o _ := (∃ n, o = .crowd n) ∨ o = .new

/-- Open and done jobs belong together. -/
def tasks : Groups crowds where
  K := Unit
  sort _ := ()
  arity _ := [([], ())]
  group o := match o with
    | .job | .done => some ()
    | _ => none
  arity_eq := by rintro _ (_ | _ | _ | _) _ own <;> first | rfl | cases own

/-- A crowd is a bag. -/
def isCrowd : {s : Unit} → Many s → Prop
  | _, .crowd _ => True
  | _, _ => False

theorem finish_turns : finish.Turns .job .done where
  same := rfl
  parts := ⟨.cons (S := withMetas crowds thing) (slot thing (0 : Fin 1)) .nil, [(0 : Fin 1)], .cons (metas := thing) (i := (0 : Fin 1)) (by simp) .nil,
    by decide, rfl, rfl⟩

/-- **The program can be read**, with crowds of any size. -/
theorem party_reads : Reads party tasks fun _ => False where
  headed := by
    rintro r rfl
    exact ⟨.job, _, rfl⟩
  turns := by
    rintro r rfl o args left k own
    injection left with _ _ head _
    obtain rfl := Sum.inl.inj head
    exact ⟨.done, finish_turns, rfl, fun _ _ => id⟩
  shut := by
    rintro s o k own i (⟨n, rfl⟩ | rfl) <;> exact absurd own (by simp [tasks])

/-- And its crowds are bags. -/
theorem party_orderless : Orderless party tasks (fun _ => False) isCrowd where
  alone := by
    rintro _ (_ | _ | n | _) crowd <;> first | rfl | exact crowd.elim
  ports := by
    rintro _ (_ | _ | n | _) crowd i j
    · exact crowd.elim
    · exact crowd.elim
    · simp
    · exact crowd.elim
  through_iff := fun _ _ _ => Iff.rfl
  settled := fun _ no => no.elim

/-- A new name, and below it something about this name. -/
abbrev below (thing : Scoped crowds ([()] ++ []) ()) : Scoped crowds [] () :=
  .op (S := crowds) Many.new (.cons (S := crowds) (bs := [()]) (s := ()) thing .nil)

/-- The nearest name. -/
abbrev its : Args crowds [([], ())] ([()] ++ []) := .cons (S := crowds) (bs := []) (s := ()) (.var .zero) .nil

abbrev waits : Scoped crowds [] () := below (.op (S := crowds) Many.job its)
abbrev finished : Scoped crowds [] () := below (.op (S := crowds) Many.done its)

/-- A crowd of two. -/
abbrev two (a b : Scoped crowds [] ()) : Scoped crowds [] () :=
  .op (S := crowds) (.crowd 2) (.cons (S := crowds) (bs := []) (s := ()) a (.cons (S := crowds) (bs := []) (s := ()) b .nil))

theorem waits_step : Step party waits finished :=
  .inside (S := crowds) (o := Many.new) (args := .cons (S := crowds) (bs := [()]) (s := ()) (.op (S := crowds) Many.job its) .nil) (i := (0 : Fin 1))
    (.inr rfl) (.here (S := crowds) (r := finish) rfl ((finish_turns.fires_unasked (fun _ => id) its).mpr trivial))

/-- Members of a crowd have no order. -/
theorem two_comm (a b : Scoped crowds [] ()) : tasks.SameMembers isCrowd (two a b) (two b a) := by
  refine (tasks.sameMembers_op_iff (o := Many.crowd 2) rfl).mpr ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), .inl trivial, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => exact Same.refl _
  | ⟨1, _⟩ => exact Same.refl _

/-- **Two jobs, each below a name of its own, in one crowd.**  The program finishes the first one.  Whoever looks for a crowd in
which the second one is finished finds it after one step. -/
theorem whichever_is_finished {Q : Program tasks.ar fun c => Option (tasks.Lab c)} (goes : party_reads.reading.Goes Q) :
    ∃ X, Runs (Modulo (Program.Reading.SameView (tasks.bags isCrowd)) (party_reads.reading.Step Q)) 1
        (party_reads.reading.view (tasks.tree (two waits waits))) X ∧
      Program.Reading.SameView (tasks.bags isCrowd) X (party_reads.reading.view (tasks.tree (two waits finished))) := by
  refine (party_reads.goal_reached_in_bags_iff party_orderless goes).mpr ⟨two finished waits, .head ⟨_, _, .refl, ?_, .refl⟩ (.refl _), _, two_comm _ _, .refl⟩
  exact .inside (S := crowds) (o := Many.crowd 2) (i := (0 : Fin 2)) (.inl ⟨2, rfl⟩) waits_step
    (args := .cons (S := crowds) (bs := []) (s := ()) waits (.cons (S := crowds) (bs := []) (s := ()) waits .nil))

end Examples

end ScopedRules

end Mettapedia.GSLT.AlikePlaces
