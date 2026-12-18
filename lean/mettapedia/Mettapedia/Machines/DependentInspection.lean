module

public import Mettapedia.Machines.DependentFold

/-!
# Where an indexed fold stops

A method asks for child results in an order which may depend on earlier
replies. Opaqueness is a property of a path. A successful answer, the
first obstructed path, and the complete sequence of requested paths
are three distinct observations of such an interaction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependentFold

open Mettapedia.TypeTheory IndexedPolynomial
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe a b c d e f g

section Interaction

variable {A : Type a} {B : A → Type b} {R : Type c} {K : Type d}

def stopAt (hidden : K → Bool) (x : R × List K) : K ⊕ R :=
  match x.2.find? hidden with
  | none => .inr x.1
  | some k => .inl k

def ask (reply : ∀ i, K ⊕ B i) (q : Computation A B R) : K ⊕ R :=
  fold Sum.inr (fun i next => (reply i).elim Sum.inl next) q

theorem ask_exact (hidden : K → Bool) (full : ∀ i, B i × List K)
    (part : ∀ i, K ⊕ B i) (ih : ∀ i, part i = stopAt hidden (full i))
    (q : Computation A B R) :
    ask part q = stopAt hidden (record full q) := by
  induction q with
  | mk shape next step =>
    cases shape with
    | inl x => rfl
    | inr i =>
      change (part i).elim Sum.inl (fun x => ask part (next x)) =
        stopAt hidden ((record full (next (full i).1)).1,
          (full i).2 ++ (record full (next (full i).1)).2)
      rw [ih]
      unfold stopAt
      simp only [List.find?_append]
      cases h : (full i).2.find? hidden with
      | none => exact step (full i).1
      | some => rfl

end Interaction

section Observers

variable {K : Type a} {R : Type b}

def forgetStop (x : K ⊕ R) : Option R := x.elim (fun _ => none) some

theorem delivered (hidden : K → Bool) (x : R × List K) (y : R) :
    forgetStop (stopAt hidden x) = some y ↔
      x.1 = y ∧ ∀ k ∈ x.2, hidden k = false := by
  have clear : x.2.find? hidden = none ↔ ∀ k ∈ x.2, hidden k = false := by
    simp [List.find?_eq_none]
  rw [← clear]
  unfold stopAt
  cases x.2.find? hidden <;> simp [forgetStop]

variable [DecidableEq K]

theorem delivery_iff (x y : R × List K) :
    (∀ hidden, forgetStop (stopAt hidden x) = forgetStop (stopAt hidden y)) ↔
      x.1 = y.1 ∧ ∀ k, k ∈ x.2 ↔ k ∈ y.2 := by
  have test (u : R × List K) (k : K) :
      forgetStop (stopAt (fun z => decide (z = k)) u) = some u.1 ↔ k ∉ u.2 := by
    simp [delivered]
    exact ⟨fun h mem => h k mem rfl, fun h _ mem e => h (e ▸ mem)⟩
  constructor
  · intro h
    have val := (delivered (fun _ => false) y x.1).mp
      ((h _).symm.trans ((delivered ..).mpr ⟨rfl, by simp⟩))
    refine ⟨val.1.symm, fun k => ?_⟩
    rw [← not_iff_not, ← test x k, ← test y k, h, val.1]
  · rintro ⟨eq, same⟩ hidden
    apply Option.ext
    intro z
    simp only [delivered, eq, same]

end Observers

section First

variable {K : Type a} {R : Type b} [DecidableEq K]

/-- Keep the first use at its original place, not the last use. -/
def firstUses : List K → List K
  | [] => []
  | k :: ks => k :: (firstUses ks).filter (fun j => decide (j ≠ k))

theorem distinct (ks : List K) : (firstUses ks).Nodup := by
  induction ks with
  | nil => simp [firstUses]
  | cons k ks ih =>
    rw [firstUses, List.nodup_cons]
    exact ⟨by simp, ih.filter _⟩

theorem first_obstruction (hidden : K → Bool) (ks : List K) :
    (firstUses ks).find? hidden = ks.find? hidden := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [firstUses, List.find?_cons, List.find?_cons]
    cases h : hidden k with
    | true => rfl
    | false =>
      rw [List.find?_filter]
      have eq : (fun a => decide (decide (a ≠ k) = true ∧ hidden a = true)) = hidden := by
        funext a
        by_cases e : a = k
        · simp [e, h]
        · simp [e]
      rw [eq, ih]

theorem off_head (hidden : K → Bool) (k : K) (xs : List K) (absent : k ∉ xs) :
    (k :: xs).find? (fun j => if j = k then false else hidden j) = xs.find? hidden := by
  simp only [List.find?_cons, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [List.find?_cons, ite_eq_right (Ne.symm absent.1), ih absent.2]

theorem separate (xs ys : List K) (dx : xs.Nodup) (dy : ys.Nodup)
    (same : ∀ hidden, xs.find? hidden = ys.find? hidden) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons k ks => have := same (fun _ => true); contradiction
  | cons k ks ih =>
    cases ys with
    | nil => have := same (fun _ => true); contradiction
    | cons j js =>
      have eq := same (fun _ => true)
      change some k = some j at eq
      cases eq
      obtain ⟨ax, dx⟩ := List.nodup_cons.mp dx
      obtain ⟨ay, dy⟩ := List.nodup_cons.mp dy
      congr 1
      apply ih _ dx dy
      intro hidden
      rw [← off_head hidden k ks ax, ← off_head hidden k js ay, same]

theorem arrival_iff (x y : R × List K) :
    (∀ hidden, stopAt hidden x = stopAt hidden y) ↔
      x.1 = y.1 ∧ firstUses x.2 = firstUses y.2 := by
  constructor
  · intro h
    have val := (delivery_iff x y).mp (fun p => congrArg forgetStop (h p))
    refine ⟨val.1, separate _ _ (distinct _) (distinct _) ?_⟩
    intro hidden
    rw [first_obstruction, first_obstruction]
    have eq := h hidden
    unfold stopAt at eq
    cases hx : x.2.find? hidden <;> cases hy : y.2.find? hidden <;>
      rw [hx, hy] at eq <;> cases eq
    rfl
  · rintro ⟨eq, trace⟩ hidden
    unfold stopAt
    rw [← first_obstruction hidden x.2, trace, first_obstruction, eq]

/-- The order map can be retained without a second copy of any
inspection witness. The payload need not have decidable equality. -/
def schedule (keys : List K) := keys.map (fun k => (firstUses keys).idxOf k)

theorem mem_firstUses (k : K) (keys : List K) : k ∈ firstUses keys ↔ k ∈ keys := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    by_cases h : k = j <;> simp [firstUses, ih, h]

theorem replay_schedule (keys : List K) (read : K → R) :
    let table := (firstUses keys).map read
    (schedule keys).mapM (fun slot => table[slot]?) = some (keys.map read) := by
  suffices lift : ∀ xs : List K, (∀ k ∈ xs, k ∈ firstUses keys) →
      (xs.map (fun k => (firstUses keys).idxOf k)).mapM
        (fun i => ((firstUses keys).map read)[i]?) = some (xs.map read) from
    lift keys (fun k => (mem_firstUses k keys).mpr)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.map_cons, List.mapM_cons, List.getElem?_map,
        List.getElem?_idxOf (h x (.head _)), ih (fun k hk => h k (.tail _ hk))]
    rfl

theorem replay_dependent {B : K → Type b} (keys : List K) (read : ∀ k, B k) :
    let rows := fun k => (⟨k,read k⟩ : Sigma B)
    let table := (firstUses keys).map rows
    (schedule keys).mapM (fun slot => table[slot]?) = some (keys.map rows) :=
  replay_schedule keys _

/-- A policy may withhold a particular visit even though the same path
was available earlier. Delivery alone now determines the ordered list. -/
theorem timed_delivery_iff (x y : R × List K) :
    (∀ hide, forgetStop (stopAt hide (x.1, x.2.zipIdx)) =
             forgetStop (stopAt hide (y.1, y.2.zipIdx))) ↔ x = y := by
  constructor
  · intro h
    obtain ⟨eq, all⟩ := (delivery_iff ..).mp h
    refine Prod.ext eq (List.ext_getElem? fun i => ?_)
    have at_i (k : K) : x.2[i]? = some k ↔ y.2[i]? = some k := by
      exact List.mem_zipIdx_iff_getElem?.symm.trans
        ((all (k,i)).trans List.mem_zipIdx_iff_getElem?)
    exact Option.ext at_i
  rintro rfl _
  rfl

/-- Select an occurrence in source order using the lengths of its
siblings. One can skip a whole subtree without reading its payloads. -/
def seek {X : Type b} : List (List X) → ℕ → Option X
  | [], _ => none
  | xs :: xss, i => if i < xs.length then xs[i]? else seek xss (i - xs.length)

theorem seek_exact {X : Type b} (parts : List (List X)) (i : ℕ) :
    seek parts i = parts.flatten[i]? := by
  induction parts generalizing i with
  | nil => simp [seek]
  | cons xs xss ih =>
    rw [seek, List.flatten_cons]
    split
    · exact (List.getElem?_append_left ‹_›).symm
    · rename_i h
      rw [ih, List.getElem?_append_right (Nat.le_of_not_gt h)]

theorem select_scheduled (keys : List K) (inspectAt : K → List R) (i : ℕ) :
    let rows := (firstUses keys).map inspectAt
    ((schedule keys).mapM (fun j => rows[j]?)).bind (fun parts => seek parts i) =
      (keys.map inspectAt).flatten[i]? := by
  dsimp only
  rw [show (schedule keys).mapM (fun j => ((firstUses keys).map inspectAt)[j]?) =
      some (keys.map inspectAt) from replay_schedule keys inspectAt]
  exact seek_exact _ _

end First

variable {Base : Type a} {Index : Base → Type b}
  {P : IndexedPolynomial.{a,b,c,d} Base Index}
  {M : ∀ t i, Fix P t i → Type e} {K : Type f}

namespace Methods

variable (m : Methods P M K)

/-- The root is an inspection too. Distinct child positions may have
the same index. The labelling determines which positions an observer
can hide independently. -/
noncomputable def visits : ∀ t i (x : Fix P t i), List K → M t i x × List (List K) :=
  Fix.eliminate P (fun t i x => List K → M t i x × List (List K))
    fun t i s children ih path =>
      let a := record (fun p => ih p (path ++ [m.label t i s p])) (m.body t i s children)
      (a.1, path :: a.2)

/-- Execute only up to the first opaque inspection. In particular
there is no request to a child of an opaque node. -/
noncomputable def inspect (hidden : List K → Bool) :
    ∀ t i (x : Fix P t i), List K → List K ⊕ M t i x :=
  Fix.eliminate P (fun t i x => List K → List K ⊕ M t i x)
    fun t i s children ih path =>
      if hidden path then .inl path
      else ask (fun p => ih p (path ++ [m.label t i s p])) (m.body t i s children)

theorem inspect_exact (hidden : List K → Bool) (t : Base) (i : Index t)
    (x : Fix P t i) (path : List K) :
    m.inspect hidden t i x path = stopAt hidden (m.visits t i x path) := by
  induction x generalizing path with
  | @roll i s children ih =>
    let full := fun p => m.visits t _ (children p) (path ++ [m.label t i s p])
    let part := fun p => m.inspect hidden t _ (children p) (path ++ [m.label t i s p])
    let q := m.body t i s children
    change (if hidden path then Sum.inl path else ask part q) =
      stopAt hidden ((record full q).1, path :: (record full q).2)
    unfold stopAt
    simp only [List.find?_cons]
    cases h : hidden path with
    | true => rfl
    | false => exact ask_exact hidden full part (fun p => ih p _) q

theorem visits_answer (t : Base) (i : Index t) (x : Fix P t i) (path : List K) :
    (m.visits t i x path).1 = m.algebra.initialSection.toFun t i x := by
  rw [← m.erasure]
  induction x generalizing path with
  | @roll i s children ih =>
    let full := fun p => m.visits t _ (children p) (path ++ [m.label t i s p])
    let previous := fun p => ((m.traced t _ (children p)).1,
      m.label t i s p :: (m.traced t _ (children p)).2)
    change (record full (m.body t i s children)).1 = (record previous (m.body t i s children)).1
    rw [erase, erase]
    exact congrArg (fun f => total f (m.body t i s children)) (funext fun p => ih p _)

theorem delivers (hidden : List K → Bool) (t : Base) (i : Index t)
    (x : Fix P t i) (v : M t i x) :
    forgetStop (m.inspect hidden t i x []) = some v ↔
      m.algebra.initialSection.toFun t i x = v ∧
        ∀ path ∈ (m.visits t i x []).2, hidden path = false := by
  rw [inspect_exact, delivered, visits_answer]

variable [DecidableEq K] (other : Methods P M K)

theorem same_delivery (t : Base) (i : Index t) (x : Fix P t i) :
    (∀ hide, forgetStop (m.inspect hide t i x []) = forgetStop (other.inspect hide t i x [])) ↔
      m.algebra.initialSection.toFun t i x = other.algebra.initialSection.toFun t i x ∧
      ∀ p, p ∈ (m.visits t i x []).2 ↔ p ∈ (other.visits t i x []).2 := by
  simp only [inspect_exact, delivery_iff, visits_answer]

theorem same_diagnosis (t : Base) (i : Index t) (x : Fix P t i) :
    (∀ hide, m.inspect hide t i x [] = other.inspect hide t i x []) ↔
      m.algebra.initialSection.toFun t i x = other.algebra.initialSection.toFun t i x ∧
      firstUses (m.visits t i x []).2 = firstUses (other.visits t i x []).2 := by
  simp only [inspect_exact, arrival_iff, visits_answer]

end Methods

end Mettapedia.Machines.DependentFold
