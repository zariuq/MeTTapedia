module

public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Graph
public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Cases
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The smallest models of Law 1486 with a source, and with a nonsquare

Every net gives a satisfiable case of `Law1486Cases`: list the squares by block, then the cover, then the
other nonsquares, and sort within each group (`exists_cover_case`, `exists_plain_case`). So if the finitely
many cases are unsatisfiable,

* a model with a source has at least 18 elements (`eighteen_le_card`);
* a model with a nonsquare has at least 11 elements (`eleven_le_card`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-! ## Lists -/

theorem neighbours_map {α β : Type} (f : α → β) (l : List α) :
    neighbours (l.map f) = (neighbours l).map (Prod.map f f) := by
  rw [neighbours, neighbours, ← List.map_tail, List.zip_map]

theorem mem_of_neighbours {α : Type} {l : List α} {p : α × α} (h : p ∈ neighbours l) :
    p.1 ∈ l ∧ p.2 ∈ l :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

theorem of_neighbours {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ p ∈ neighbours l, R p.1 p.2
  | [], _, _, h => by simp [neighbours] at h
  | [_], _, _, h => by simp [neighbours] at h
  | x :: y :: l, hl, p, h => by
    rcases List.mem_cons.mp (show p ∈ (x, y) :: neighbours (y :: l) from h) with rfl | h
    · exact (List.pairwise_cons.mp hl).1 y List.mem_cons_self
    · exact of_neighbours (List.pairwise_cons.mp hl).2 p h

theorem zip_fst_sublist {α β : Type} : ∀ (l : List α) (l' : List β),
    ((l.zip l').map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, _ :: l' => (zip_fst_sublist l l').cons_cons a

theorem neighbours_nodup {α : Type} {l : List α} (h : l.Nodup) :
    ((neighbours l).map Prod.fst).Nodup := by
  exact h.sublist (zip_fst_sublist _ _)

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

theorem cons_le {a b : Bool} {l l' : List Bool} : a :: l ≤ b :: l' ↔ a < b ∨ a = b ∧ l ≤ l' := by
  rw [← not_lt, List.cons_lt_cons_iff, ← not_lt]
  cases a <;> cases b <;> simp

/-- A function with prescribed values at different arguments. -/
theorem exists_function {α β : Type} (d : β) {D : List (α × β)} (h : (D.map Prod.fst).Nodup) :
    ∃ f : α → β, ∀ p ∈ D, f p.1 = p.2 := by
  classical
  refine ⟨fun a => if h : ∃ p ∈ D, p.1 = a then h.choose.2 else d, fun p hp => ?_⟩
  have hex : ∃ q ∈ D, q.1 = p.1 := ⟨p, hp, rfl⟩
  show (if h : ∃ q ∈ D, q.1 = p.1 then h.choose.2 else d) = p.2
  rw [dite_eq_left hex, List.inj_on_of_nodup_map h hex.choose_spec.1 hp hex.choose_spec.2]

/-! ## The ordering clauses -/

variable {n : ℕ}

theorem descend_true (v : Atom n → Bool) (a : Fin n) : ∀ (rest : List (Atom n × Atom n)) (i : ℕ)
    (pre : List (Lit n)),
    (∀ j, v (.same a (i + j)) = true ↔ (∀ l ∈ pre, v l.1 ≠ l.2) ∧
      ∀ k ≤ j, ∀ p, rest[k]? = some p → v p.1 = v p.2) →
    ((∀ l ∈ pre, v l.1 ≠ l.2) → rest.map (fun p => v p.2) ≤ rest.map fun p => v p.1) →
    ∀ c ∈ descend a i pre rest, ∃ l ∈ c, v l.1 = l.2
  | [], _, _, _, _, _, hc => by simp [descend] at hc
  | (x, y) :: rest, i, pre, hs, ho, c, hc => by
    have h0 : v (.same a i) = true ↔ (∀ l ∈ pre, v l.1 ≠ l.2) ∧ v x = v y := by
      have := hs 0
      rw [Nat.add_zero] at this
      rw [this]
      refine and_congr_right fun _ => ⟨fun h => h 0 le_rfl _ rfl, fun h k hk p hp => ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      cases hp
      exact h
    have hcase : (∃ l ∈ pre, v l.1 = l.2) ∨ ((∀ l ∈ pre, v l.1 ≠ l.2) ∧
        (v y < v x ∨ v y = v x ∧ rest.map (fun p => v p.2) ≤ rest.map fun p => v p.1)) := by
      by_cases h : ∃ l ∈ pre, v l.1 = l.2
      · exact .inl h
      · push Not at h
        exact .inr ⟨h, cons_le.mp (ho h)⟩
    simp only [descend, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · rcases hcase with ⟨l, hl, h⟩ | ⟨_, h⟩
      · exact ⟨l, List.mem_append_left _ hl, h⟩
      · cases hx : v x
        · refine ⟨(y, false), by simp, ?_⟩
          rcases h with h | h
          · rw [hx] at h; exact absurd h (by simp)
          · exact h.1.trans hx
        · exact ⟨(x, true), by simp, hx⟩
    · rcases hcase with ⟨l, hl, h⟩ | ⟨h, _⟩
      · exact ⟨l, List.mem_append_left _ hl, h⟩
      · cases hx : v x
        · cases hy : v y
          · exact ⟨(.same a i, true), by simp, h0.mpr ⟨h, hx.trans hy.symm⟩⟩
          · exact ⟨(y, true), by simp, hy⟩
        · exact ⟨(x, true), by simp, hx⟩
    · rcases hcase with ⟨l, hl, h⟩ | ⟨h, _⟩
      · exact ⟨l, List.mem_append_left _ hl, h⟩
      · cases hx : v x
        · exact ⟨(x, false), by simp, hx⟩
        · cases hy : v y
          · exact ⟨(y, false), by simp, hy⟩
          · exact ⟨(.same a i, true), by simp, h0.mpr ⟨h, hx.trans hy.symm⟩⟩
    · refine descend_true v a rest (i + 1) _ (fun j => ?_) (fun h => ?_) c hc
      · rw [show i + 1 + j = i + (j + 1) by omega, hs (j + 1)]
        simp only [List.mem_singleton, forall_eq, ne_eq, Bool.not_eq_false]
        rw [h0]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 0 (Nat.zero_le _) _ rfl⟩, fun k hk p hp => h2 (k + 1) (by omega) p hp⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun k hk p hp => ?_⟩
          cases k with
          | zero => cases hp; exact h2
          | succ k => exact h3 k (by omega) p hp
      · simp only [List.mem_singleton, forall_eq, ne_eq, Bool.not_eq_false] at h
        obtain ⟨h1, h2⟩ := h0.mp h
        rcases cons_le.mp (ho h1) with h3 | h3
        · exact absurd (show v y < v x from h3) (by rw [h2]; exact lt_irrefl _)
        · exact h3.2

/-! ## From a sorted list of vertices to a valuation -/

section Lists

variable {V : Type} {E : V → V → Prop} {S : V → Prop}

open Classical in
/-- What is compared for squares: the loop and the edges to the cover. -/
noncomputable def squareKey (E : V → V → Prop) (X : List V) (v : V) : List Bool :=
  decide (E v v) :: X.map fun x => decide (E v x)

open Classical in
/-- What is compared for nonsquares outside the cover: the edges from the cover and from the squares. -/
noncomputable def otherKey (E : V → V → Prop) (X Q : List V) (v : V) : List Bool :=
  (X ++ Q).map fun x => decide (E x v)

theorem satisfiable_of_lists (N : Net E S) {Q X R : List V} {b : V → ℕ}
    (nodup : (Q ++ (X ++ R)).Nodup) (all : ∀ v, v ∈ Q ++ (X ++ R)) (hQ : ∀ v ∈ Q, S v)
    (hX : ∀ v ∈ X, ¬ S v) (hR : ∀ v ∈ R, ¬ S v)
    (blocks : ∀ p ∈ X.zipIdx, ∀ s ∈ Q, (E p.1 s ↔ b s = p.2))
    (apart : ∀ t ∈ X, ∀ t' ∈ X, ∀ v, E t v → E t' v → t = t')
    (sortQ : ∀ p ∈ neighbours Q, b p.1 = b p.2 → squareKey E X p.2 ≤ squareKey E X p.1)
    (sortR : ∀ p ∈ neighbours R, otherKey E X Q p.2 ≤ otherKey E X Q p.1)
    (hn : (Q ++ (X ++ R)).length = n) :
    ∃ v : Atom n → Bool, ∀ c ∈ clauses n (Q.map b) X.length, ∃ l ∈ c, v l.1 = l.2 := by
  classical
  subst hn
  set L := Q ++ (X ++ R) with hL
  let ℓ : Fin L.length → V := fun a => L[a]
  have hall : (List.finRange L.length).map ℓ = L := List.map_getElem_finRange L
  have hinj : Function.Injective ℓ := fun a c h => Fin.ext ((List.Nodup.getElem_inj_iff nodup).mp h)
  have hsurj : ∀ v, ∃ a, ℓ a = v := fun v => by
    obtain ⟨a, h⟩ := List.mem_iff_get.mp (all v)
    exact ⟨a, h⟩
  set F := List.finRange L.length with hF
  have hm : (Q.map b).length = Q.length := List.length_map _
  have h1 : (F.take Q.length).map ℓ = Q := by rw [List.map_take, hall, hL, List.take_left]
  have h2 : (F.drop Q.length).map ℓ = X ++ R := by rw [List.map_drop, hall, hL, List.drop_left]
  have h3 : ((F.drop Q.length).take X.length).map ℓ = X := by rw [List.map_take, h2, List.take_left]
  have h4 : ((F.drop Q.length).drop X.length).map ℓ = R := by rw [List.map_drop, h2, List.drop_left]
  have h5 : (F.take Q.length).zip (Q.map b) = (F.take Q.length).map fun a => (a, b (ℓ a)) := by
    have : Q.map b = (F.take Q.length).map (b ∘ ℓ) := by rw [← List.map_map, h1]
    rw [this, zip_map_self]
    rfl
  unfold clauses
  rw [hm]
  simp only [← hF]
  rw [h5]
  generalize F.take Q.length = A at h1 h5 ⊢
  generalize hB : F.drop Q.length = B at h2 h3 h4 ⊢
  generalize B.take X.length = C at h3 ⊢
  generalize B.drop X.length = D at h4 ⊢
  have hF' : ∀ a, a ∈ F := List.mem_finRange
  have hA : ∀ a ∈ A, ℓ a ∈ Q := fun a h => h1 ▸ List.mem_map_of_mem h
  have hB' : ∀ a ∈ B, ¬ S (ℓ a) := fun a h => by
    have : ℓ a ∈ X ++ R := h2 ▸ List.mem_map_of_mem h
    rcases List.mem_append.mp this with h | h
    · exact hX _ h
    · exact hR _ h
  have hC : ∀ a ∈ C, ℓ a ∈ X := fun a h => h3 ▸ List.mem_map_of_mem h
  have hsq : ∀ v, S v → ∃ a ∈ A, ℓ a = v := fun v h => by
    have : v ∈ Q := by
      rcases List.mem_append.mp (all v) with h' | h'
      · exact h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact (hX _ h' h).elim
        · exact (hR _ h' h).elim
    rw [← h1] at this
    exact List.mem_map.mp this
  -- the pairs compared for each label
  let pq : (Fin L.length × ℕ) × (Fin L.length × ℕ) → List (Atom L.length × Atom L.length) := fun p =>
    (.edge p.1.1 p.1.1, .edge p.2.1 p.2.1) :: C.map fun x => (.edge p.1.1 x, .edge p.2.1 x)
  let pr : Fin L.length × Fin L.length → List (Atom L.length × Atom L.length) := fun p =>
    (C ++ (A.map fun a => (a, b (ℓ a))).map Prod.fst).map fun x => (.edge x p.1, .edge x p.2)
  have hAD : (A ++ D).Nodup := by
    have : ((A ++ D).map ℓ).Nodup := by
      rw [List.map_append, h1, h4]
      exact nodup.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _))
    exact this.of_map
  obtain ⟨pairs, hpairs⟩ := exists_function (α := Fin L.length)
    (β := List (Atom L.length × Atom L.length)) []
    (D := (neighbours (A.map fun a => (a, b (ℓ a)))).map (fun p => (p.1.1, pq p)) ++
      (neighbours D).map fun p => (p.1, pr p)) (by
      rw [List.map_append, List.map_map, List.map_map, neighbours_map, List.map_map]
      refine (List.nodup_append.mp hAD) |> fun ⟨h, h', hd⟩ => List.nodup_append.mpr
        ⟨neighbours_nodup h, neighbours_nodup h', fun x hx y hy => hd x ?_ y ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (mem_of_neighbours hp).1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact (mem_of_neighbours hp).1)
  let ev : Atom L.length → Bool := fun a => match a with
    | .edge u w => decide (E (ℓ u) (ℓ w))
    | _ => false
  let v : Atom L.length → Bool := fun a => match a with
    | .edge u w => decide (E (ℓ u) (ℓ w))
    | .walk u w x => decide (E (ℓ u) (ℓ x) ∧ E (ℓ x) (ℓ w))
    | .same a i => decide (∀ k ≤ i, ∀ p, (pairs a)[k]? = some p → ev p.1 = ev p.2)
  have ve : ∀ u w, v (.edge u w) = decide (E (ℓ u) (ℓ w)) := fun _ _ => rfl
  have vw : ∀ u w x, v (.walk u w x) = decide (E (ℓ u) (ℓ x) ∧ E (ℓ x) (ℓ w)) := fun _ _ _ => rfl
  have vs : ∀ a i, v (.same a i) = true ↔ ∀ k ≤ i, ∀ p, (pairs a)[k]? = some p → ev p.1 = ev p.2 :=
    fun _ _ => decide_eq_true_iff
  refine ⟨v, fun c hc => ?_⟩
  simp only [walkClauses, netClauses, orderClauses, List.mem_append, List.mem_flatMap, List.mem_map]
    at hc
  rcases hc with (⟨u, _, w, _, ⟨x, _, hc⟩ | ⟨x, _, y, hy, rfl⟩⟩ | hc) | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    by_cases h : E (ℓ u) (ℓ x) ∧ E (ℓ x) (ℓ w)
    · rcases hc with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [ve, h.1]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [ve, h.2]⟩
      · exact ⟨_, List.mem_cons_self, by simp [vw, h]⟩
    · rcases hc with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, by simpa [vw] using h⟩
      · exact ⟨_, List.mem_cons_self, by simpa [vw] using h⟩
      · by_cases h' : E (ℓ u) (ℓ x)
        · exact ⟨(.edge x w, false), by simp, by simpa [ve] using fun h'' => h ⟨h', h''⟩⟩
        · exact ⟨(.edge u x, false), by simp, by simpa [ve] using h'⟩
  · have hne : y ≠ x := ne_of_lt (by simpa using (List.mem_filter.mp hy).2)
    by_cases h : E (ℓ u) (ℓ x) ∧ E (ℓ x) (ℓ w)
    · refine ⟨(.walk u w y, false), by simp, ?_⟩
      simp only [vw, decide_eq_false_iff_not]
      exact fun h' => hne (hinj (N.unique _ _ _ _ h'.1 h'.2 h.1 h.2))
    · exact ⟨(.walk u w x, false), by simp, by simpa [vw] using h⟩
  · rcases hc with ((((⟨u, _, s, ⟨a, ha, rfl⟩, rfl⟩ | ⟨u, _, rfl⟩) | ⟨w, hw, rfl⟩) |
      ⟨w, hw, x, _, rfl⟩) | ⟨x, hx, s, ⟨a, ha, rfl⟩, rfl⟩) | ⟨x, hx, y, hy, w, _, rfl⟩
    · obtain ⟨y, h, h'⟩ := N.reach (ℓ u) (ℓ a) (hQ _ (hA a ha))
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨_, List.mem_map.mpr ⟨x, hF' x, rfl⟩, by simp [vw, h, h']⟩
    · obtain ⟨y, h, h'⟩ := N.exit (ℓ u)
      obtain ⟨a, ha, rfl⟩ := hsq y h
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, by simp [ve, h']⟩
    · obtain ⟨y, h, h'⟩ := N.entry (ℓ w) (hB' w hw)
      obtain ⟨a, ha, rfl⟩ := hsq y h
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, by simp [ve, h']⟩
    · by_cases h : E (ℓ w) (ℓ x)
      · exact ⟨(.edge x w, false), by simp, by simpa [ve] using N.open_ _ _ (hB' w hw) h⟩
      · exact ⟨(.edge w x, false), by simp, by simpa [ve] using h⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      have hp : (ℓ x.1, x.2) ∈ X.zipIdx := by
        rw [← h3, List.zipIdx_map]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have := blocks _ hp (ℓ a) (hA a ha)
      simp only [ve]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
      exact this
    · have hne : y ≠ x := ne_of_lt (by simpa using (List.mem_filter.mp hy).2)
      by_cases h : E (ℓ x) (ℓ w)
      · refine ⟨(.edge y w, false), by simp, ?_⟩
        simp only [ve, decide_eq_false_iff_not]
        exact fun h' => hne (hinj (apart _ (hC y (List.mem_filter.mp hy).1) _ (hC x hx) _ h' h))
      · exact ⟨(.edge x w, false), by simp, by simpa [ve] using h⟩
  · have hv : ∀ ps : List (Atom L.length × Atom L.length), (∀ p ∈ ps, (ev p.1 = v p.1 ∧ ev p.2 = v p.2)) →
        ∀ a, pairs a = ps → (ps.map (fun p => v p.2) ≤ ps.map fun p => v p.1) →
        ∀ c ∈ descend a 0 [] ps, ∃ l ∈ c, v l.1 = l.2 := fun ps hps a ha ho =>
      descend_true v a ps 0 [] (fun j => by
        rw [Nat.zero_add, vs, ha]
        simp only [List.not_mem_nil, false_implies, implies_true, true_and]
        refine forall₂_congr fun k _ => forall₂_congr fun p hp => ?_
        obtain ⟨h, h'⟩ := hps p (List.mem_of_getElem? hp)
        rw [h, h']) fun _ => ho
    rcases hc with ⟨p, hp, hc⟩ | ⟨p, hp, hc⟩
    · split at hc
      case isFalse => simp at hc
      case isTrue hpq =>
        refine hv (pq p) ?_ _ (hpairs (p.1.1, pq p) (List.mem_append_left _
          (List.mem_map.mpr ⟨p, hp, rfl⟩))) ?_ c hc
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨rfl, rfl⟩
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
            exact ⟨rfl, rfl⟩
        · rw [neighbours_map] at hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have := sortQ (ℓ q.1, ℓ q.2) (by
            rw [← h1, neighbours_map]
            exact List.mem_map.mpr ⟨q, hq, rfl⟩) hpq
          have e : ∀ a : Fin L.length, squareKey E X (ℓ a) =
              v (.edge a a) :: C.map fun x => v (.edge a x) := fun a => by
            rw [squareKey]
            conv_lhs => rw [← h3, List.map_map]
            rfl
          rw [e, e] at this
          simpa [pq, Function.comp_def] using this
    · refine hv (pr p) ?_ _ (hpairs (p.1, pr p) (List.mem_append_right _
          (List.mem_map.mpr ⟨p, hp, rfl⟩))) ?_ c hc
      · intro q hq
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨rfl, rfl⟩
      · have := sortR (ℓ p.1, ℓ p.2) (by
          rw [← h4, neighbours_map]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        have e : ∀ a : Fin L.length, otherKey E X Q (ℓ a) =
            (C ++ A).map fun x => v (.edge x a) := fun a => by
          rw [otherKey]
          conv_lhs => rw [← h3, ← h1, ← List.map_append, List.map_map]
          rfl
        rw [e, e] at this
        simpa [pr, Function.comp_def] using this

/-! ## Sorting the vertices of a net -/

/-- Sort by a value in a linear order. -/
theorem exists_sorted {K : Type} [LinearOrder K] (f : V → K) (l : List V) :
    ∃ l' : List V, l'.Perm l ∧ l'.Pairwise fun v w => f v ≤ f w := by
  classical
  let R := fun v w => f v ≤ f w
  have : Std.Total R := ⟨fun v w => le_total (f v) (f w)⟩
  have : IsTrans V R := ⟨fun _ _ _ h h' => le_trans h h'⟩
  exact ⟨l.insertionSort R, List.perm_insertionSort R l, List.pairwise_insertionSort R l⟩

/-- For every list of nonsquares that satisfies the conditions on a cover, the remaining vertices can be
listed as the clauses require. -/
theorem exists_lists [Fintype V] (N : Net E S) {X : List V} (hnd : X.Nodup) (hX : ∀ v ∈ X, ¬ S v)
    {b : V → ℕ} (blocks : ∀ p ∈ X.zipIdx, ∀ s, S s → (E p.1 s ↔ b s = p.2))
    (apart : ∀ t ∈ X, ∀ t' ∈ X, ∀ v, E t v → E t' v → t = t') :
    ∃ Q : List V, Q.Nodup ∧ (∀ v, v ∈ Q ↔ S v) ∧ (Q.map b).Pairwise (· ≤ ·) ∧
      Q.length + X.length ≤ Fintype.card V ∧
      ∃ v : Atom (Fintype.card V) → Bool,
        ∀ c ∈ clauses (Fintype.card V) (Q.map b) X.length, ∃ l ∈ c, v l.1 = l.2 := by
  classical
  obtain ⟨Q, hQp, hQs⟩ := exists_sorted
    (fun v => (toLex (b v, OrderDual.toDual (squareKey E X v)) : ℕ ×ₗ (List Bool)ᵒᵈ))
    (univ.filter S).toList
  obtain ⟨R, hRp, hRs⟩ := exists_sorted
    (fun v => OrderDual.toDual (otherKey E X Q v)) (univ.filter fun v => ¬ S v ∧ v ∉ X).toList
  have mQ : ∀ v, v ∈ Q ↔ S v := fun v => by rw [hQp.mem_iff, mem_toList, mem_filter]; simp
  have mR : ∀ v, v ∈ R ↔ ¬ S v ∧ v ∉ X := fun v => by rw [hRp.mem_iff, mem_toList, mem_filter]; simp
  have nQ : Q.Nodup := hQp.nodup_iff.mpr (nodup_toList _)
  have nR : R.Nodup := hRp.nodup_iff.mpr (nodup_toList _)
  have nodup : (Q ++ (X ++ R)).Nodup := by
    refine List.nodup_append.mpr ⟨nQ, List.nodup_append.mpr ⟨hnd, nR, ?_⟩, ?_⟩
    · rintro v hv w hw rfl
      exact ((mR v).mp hw).2 hv
    · rintro v hv w hw rfl
      rcases List.mem_append.mp hw with hw | hw
      · exact hX v hw ((mQ v).mp hv)
      · exact ((mR v).mp hw).1 ((mQ v).mp hv)
  have all : ∀ v, v ∈ Q ++ (X ++ R) := fun v => by
    by_cases h : S v
    · exact List.mem_append_left _ ((mQ v).mpr h)
    · by_cases h' : v ∈ X
      · exact List.mem_append_right _ (List.mem_append_left _ h')
      · exact List.mem_append_right _ (List.mem_append_right _ ((mR v).mpr ⟨h, h'⟩))
  have len : (Q ++ (X ++ R)).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nodup, ← card_univ]
    congr 1
    ext v
    simp only [List.mem_toFinset, mem_univ, iff_true]
    exact all v
  refine ⟨Q, nQ, mQ, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hQs.imp fun h => (Prod.Lex.monotone_fst _ _ h)
  · rw [← len, List.length_append, List.length_append]
    omega
  · refine satisfiable_of_lists N nodup all (fun v h => (mQ v).mp h) hX
      (fun v h => ((mR v).mp h).1) (fun p hp s hs => blocks p hp s ((mQ s).mp hs)) apart ?_ ?_ len
    · intro p hp hpb
      have h := of_neighbours hQs p hp
      rcases Prod.Lex.le_iff.mp h with h | h
      · exact absurd h (by simp [hpb])
      · exact h.2
    · exact fun p hp => of_neighbours hRs p hp

/-! ## Block sizes -/

theorem mem_expand {j : ℕ} : ∀ {bs : List ℕ} {i : ℕ}, j ∈ expand i bs → i ≤ j
  | [], _, h => by simp [expand] at h
  | b :: bs, i, h => by
    rcases List.mem_append.mp h with h | h
    · exact (List.eq_of_mem_replicate h).ge
    · exact (Nat.le_succ i).trans (mem_expand h)

theorem expand_sorted : ∀ (bs : List ℕ) (i : ℕ), (expand i bs).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | b :: bs, i => List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr le_rfl),
      expand_sorted bs (i + 1), fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx]
        exact (Nat.le_succ i).trans (mem_expand hy)⟩

theorem count_expand (j : ℕ) : ∀ (bs : List ℕ) (i : ℕ),
    (expand i bs).count (i + j) = (bs[j]?).getD 0
  | [], _ => by simp [expand]
  | b :: bs, i => by
    rw [expand, List.count_append, List.count_replicate]
    cases j with
    | zero =>
      have : (expand (i + 1) bs).count i = 0 :=
        List.count_eq_zero.mpr fun h => by have := mem_expand h; omega
      simp [this]
    | succ j =>
      have : (i == i + (j + 1)) = false := by simp
      rw [this, show i + (j + 1) = i + 1 + j by omega, count_expand j bs (i + 1)]
      simp

/-- A sorted list of numbers below `r` is given by its block sizes. -/
theorem expand_counts {ks : List ℕ} {r : ℕ} (h : ks.Pairwise (· ≤ ·)) (hr : ∀ k ∈ ks, k < r) :
    expand 0 ((List.range r).map fun i => ks.count i) = ks := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h h' => le_antisymm h h')
    (expand_sorted _ _) h (List.perm_iff_count.mpr fun j => ?_)
  have := count_expand j ((List.range r).map fun i => ks.count i) 0
  rw [Nat.zero_add] at this
  rw [this, List.getElem?_map]
  by_cases hj : j < r
  · rw [List.getElem?_range hj]
    rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj)]
    exact (List.count_eq_zero.mpr fun h => hj (hr j h)).symm

theorem sum_counts {ks : List ℕ} {r : ℕ} (h : ks.Pairwise (· ≤ ·)) (hr : ∀ k ∈ ks, k < r) :
    ((List.range r).map fun i => ks.count i).sum = ks.length := by
  have len : ∀ (bs : List ℕ) (i : ℕ), (expand i bs).length = bs.sum := by
    intro bs
    induction bs with
    | nil => intro i; rfl
    | cons b bs ih => intro i; simp [expand, ih]
  rw [← len _ 0, expand_counts h hr]

/-! ## Covers made of nonsquares -/

/-- **Every net with a nonempty cover of nonsquares gives a satisfiable case.** -/
theorem exists_cover_case [Fintype V] (N : Net E S) {r : ℕ} (hr : 0 < r) {X : Fin r → V}
    (hX : Cover E S X) (hns : ∀ i, ¬ S (X i)) :
    ∃ bs ∈ coverCases (Fintype.card V), ∃ v : Atom (Fintype.card V) → Bool,
      ∀ c ∈ clauses (Fintype.card V) (expand 0 bs) bs.length, ∃ l ∈ c, v l.1 = l.2 := by
  classical
  -- number the cover so that the blocks do not grow
  let size : (Fin r → V) → Fin r → ℕ := fun Y i => (univ.filter fun s => S s ∧ E (Y i) s).card
  obtain ⟨Y, hY, hYns, hdesc⟩ : ∃ Y : Fin r → V, Cover E S Y ∧ (∀ i, ¬ S (Y i)) ∧
      ∀ i j, i ≤ j → size Y j ≤ size Y i := by
    let π := Tuple.sort fun i => OrderDual.toDual (size X i)
    exact ⟨X ∘ π, Net.Cover.comp hX π, fun i => hns _, fun i j h =>
      Tuple.monotone_sort (fun i => OrderDual.toDual (size X i)) h⟩
  have inj := Net.Cover.injective N hY
  let b : V → ℕ := fun s => if h : ∃ i, E (Y i) s then h.choose.val else 0
  have hb : ∀ s, S s → ∀ i : Fin r, E (Y i) s ↔ b s = i := fun s hs i => by
    have h := hY.covers s hs
    have e : b s = h.choose.val := dite_eq_left h
    rw [e]
    exact ⟨fun h' => congrArg _ (hY.apart _ _ s h.choose_spec h'), fun h' => Fin.ext h' ▸ h.choose_spec⟩
  obtain ⟨Q, nQ, mQ, sorted, len, v, hv⟩ := exists_lists N (X := List.ofFn Y) (b := b)
    (List.nodup_ofFn.mpr inj) (by simpa [List.mem_ofFn] using hYns)
    (by
      rintro ⟨x, i⟩ hp s hs
      obtain ⟨hi, hx⟩ := List.mem_zipIdx_iff_getElem?.mp hp |> List.getElem?_eq_some_iff.mp
      rw [List.length_ofFn] at hi
      rw [List.getElem_ofFn] at hx
      have := hb s hs ⟨i, hi⟩
      rwa [show Y ⟨i, hi⟩ = x from hx] at this)
    (by
      rintro _ ht _ ht' v h h'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht'
      rw [hY.apart i j v h h'])
  rw [List.length_ofFn] at len hv
  have small : ∀ k ∈ Q.map b, k < r := fun k hk => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, hi⟩ := hY.covers s ((mQ s).mp hs)
    rw [(hb s ((mQ s).mp hs) i).mp hi]
    exact i.2
  have hcount : ∀ i : Fin r, (Q.map b).count i.val = size Y i := fun i => by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (nQ.filter _)]
    congr 1
    ext s
    simp only [List.mem_toFinset, List.mem_filter, mQ, Function.comp_apply, beq_iff_eq, mem_filter,
      mem_univ, true_and]
    exact and_congr_right fun hs => (hb s hs i).symm
  refine ⟨(List.range r).map fun i => (Q.map b).count i, List.mem_filter.mpr ⟨?_, ?_⟩, v, ?_⟩
  · refine mem_shapes _ ?_ ?_ ?_
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj h => ?_
      have := hdesc ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩ h.le
      rw [← hcount, ← hcount] at this
      exact this
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      have hi := List.mem_range.mp hi
      constructor
      · rw [hcount ⟨i, hi⟩]
        obtain ⟨s, hs, h⟩ := N.exit (Y ⟨i, hi⟩)
        exact card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs, h⟩⟩
      · exact (hcount ⟨i, hi⟩).trans_le (card_le_univ _)
    · rw [sum_counts sorted small, List.length_map, List.length_map, List.length_range]
      exact len
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil, decide_not, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not]
    omega
  · rw [expand_counts sorted small, List.length_map, List.length_range]
    exact hv

/-- **Every net with a nonsquare gives a satisfiable case without a cover.** -/
theorem exists_plain_case [Fintype V] (N : Net E S) {w : V} (hw : ¬ S w) :
    ∃ m, 0 < m ∧ m < Fintype.card V ∧ ∃ v : Atom (Fintype.card V) → Bool,
      ∀ c ∈ clauses (Fintype.card V) (List.replicate m 0) 0, ∃ l ∈ c, v l.1 = l.2 := by
  classical
  obtain ⟨Q, nQ, mQ, -, -, v, hv⟩ := exists_lists N (X := []) (b := fun _ => 0) List.nodup_nil
    (by simp) (by simp) (by simp)
  refine ⟨Q.length, ?_, ?_, v, ?_⟩
  · obtain ⟨s, hs, _⟩ := N.exit w
    exact List.length_pos_of_mem ((mQ s).mpr hs)
  · rw [← List.toFinset_card_of_nodup nQ]
    exact card_lt_univ_of_notMem (x := w) (by simpa [mQ] using hw)
  · rw [List.map_const'] at hv
    exact hv

end Lists

/-! ## Models -/

variable {M : Type} [Fintype M] {m : M → M → M}

/-- **A model with a source has at least 18 elements**, if the listed cases are unsatisfiable. -/
theorem eighteen_le_card (cases : ∀ n ≤ 16, ∀ bs ∈ coverCases n, (coverCnf n bs).Unsat)
    (hm : SatisfiesLaw1486 m) {a : M} (ha : ¬ Entered m a) : 18 ≤ Fintype.card M := by
  classical
  by_contra hlt
  have hV : Fintype.card {v // Entered m v} ≤ 16 := by
    have : Fintype.card {v // Entered m v} < Fintype.card M := Fintype.card_subtype_lt ha
    omega
  let T : Finset {v // Entered m v} := univ.filter fun t => Arrow m a t.1
  let e := T.equivFin
  have he : ∀ i, Arrow m a (e.symm i).1.1 := fun i => (mem_filter.mp (e.symm i).2).2
  have mem : ∀ z, (⟨m a (m z z), a, z, rfl⟩ : {v // Entered m v}) ∈ T := fun z =>
    mem_filter.mpr ⟨mem_univ _, z, rfl⟩
  have hX : Cover (fun u v : {v // Entered m v} => Arrow m u.1 v.1) (fun v => v.1 ∈ Squares m)
      fun i => (e.symm i).1 := by
    refine ⟨fun s hs => ?_, fun i j v hi hj => ?_⟩
    · obtain ⟨z, hz⟩ := hs
      refine ⟨e ⟨_, mem z⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      show Arrow m (m a (m z z)) s.1
      rw [← hz]
      exact arrow_mul_sq hm a z
    · exact e.symm.injective (Subtype.ext (Subtype.ext
        ((mul_of_path hm (he i) hi).symm.trans (mul_of_path hm (he j) hj))))
  obtain ⟨bs, hbs, v, hv⟩ := exists_cover_case (net_of_law hm) (card_pos.mpr ⟨_, mem a⟩) hX
    fun i => source_succ_not_square hm ha (he i)
  exact not_satisfiable (cases _ hV bs hbs) v hv

/-- **A model with a nonsquare has at least 11 elements**, if the listed cases are unsatisfiable. -/
theorem eleven_le_card (cover : ∀ n ≤ 16, ∀ bs ∈ coverCases n, (coverCnf n bs).Unsat)
    (plain : ∀ n ≤ 10, ∀ k, 0 < k → k < n → (plainCnf n k).Unsat) (hm : SatisfiesLaw1486 m) {a : M}
    (ha : a ∉ Squares m) : 11 ≤ Fintype.card M := by
  classical
  by_contra hlt
  by_cases h : ∃ b, ¬ Entered m b
  · obtain ⟨b, hb⟩ := h
    have := eighteen_le_card cover hm hb
    omega
  · push Not at h
    have hV : Fintype.card {v // Entered m v} = Fintype.card M :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv h)
    obtain ⟨k, hk, hk', v, hv⟩ := exists_plain_case (net_of_law hm) (w := ⟨a, h a⟩) ha
    exact not_satisfiable (plain _ (by omega) k hk hk') v hv

#print axioms exists_cover_case
#print axioms eighteen_le_card
#print axioms eleven_le_card

end Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486
