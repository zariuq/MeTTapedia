module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.NestedWords
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Routes

/-!
# Checked rule applications fit

A rule application is checked: its template matches the subject (`Matches`) and has one
collection site (`sites`). The subject is a term of the source theory, without collection
patterns (`collectionFree`).

* `matching_fits`: **the occurrence at the site fits**: every member field receives exactly one
  contribution. Under a folding receiving constructor, a member field is a constructor application
  such as `Tag(x)` or `B()`, a bound variable or a binder, and the argument it matches makes
  exactly one contribution (`member_contributes`); under one that does not fold, every argument
  makes exactly one contribution.
  The unit of a folding receiving constructor as a member field contributes nothing; the other
  argument then has to contribute the whole collection, so its image is a collection, and a
  pattern whose image is a collection has a site (`unit_member_collection`, `collection_site`): a
  second site. `ruleWordAt_fits` states the same through `ruleWordAt`.
* `checked_fits`: every source derivation of checked rule applications fits. `checked_carries`,
  `checked_target_carries`: from a folding bag, when such a derivation is well-formed, the
  derivation its occurrences give (`own`) carries, and the translation is that derivation.
* `twoTags_matched_carries`: `TwoTags` on `Use(P(Tag(A),Tag(B)))`, a matched application of a
  declared rule with two member fields.
* Controls: with two sites the unit can be a member field, and the occurrence at the outer site
  does not fit (`twoSites_control`); a subject with a collection pattern under a member field's
  constructor gives that field two members (`collectionArgument_control`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

/-! ## Terms without collection patterns -/

mutual

/-- **A pattern without collection patterns**, such as a term of a source theory before
packing. -/
def collectionFree : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ xs => collectionFreeAll xs
  | .lambda _ b => collectionFree b
  | .multiLambda _ _ b => collectionFree b
  | .subst b x => collectionFree b && collectionFree x
  | .collection _ _ _ => false
termination_by structural t => t

def collectionFreeAll : List Pattern → Bool
  | [] => true
  | x :: xs => collectionFree x && collectionFreeAll xs
termination_by structural xs => xs

end

theorem collectionFreeAll_iff :
    ∀ xs : List Pattern, collectionFreeAll xs = true ↔ ∀ x ∈ xs, collectionFree x = true
  | [] => by simp [collectionFreeAll]
  | x :: xs => by
    rw [collectionFreeAll, Bool.and_eq_true, collectionFreeAll_iff xs, List.forall_mem_cons]

theorem collectionFree_apply (h : String) (xs : List Pattern) :
    collectionFree (.apply h xs) = true ↔ ∀ x ∈ xs, collectionFree x = true := by
  rw [collectionFree, collectionFreeAll_iff]

/-- The subterms of a pattern without collection patterns have none. -/
theorem collectionFree_at (a : List ℕ) : ∀ (t u : Pattern) (d : ℕ), collectionFree t = true →
    subtermAt a t = some (u, d) → collectionFree u = true := by
  induction a with
  | nil =>
    intro t u d free h
    simp only [subtermAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact free
  | cons i a ih =>
    intro t u d free h
    cases t with
    | apply c xs =>
      rw [collectionFree_apply] at free
      simp only [subtermAt] at h
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp h
      exact ih x u d (free x (List.mem_of_getElem? hx)) hs
    | lambda n b =>
      cases i with
      | zero =>
        rw [collectionFree] at free
        simp only [subtermAt] at h
        obtain ⟨⟨u', d'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact ih b _ d' free hs
      | succ i => simp [subtermAt] at h
    | _ => simp [subtermAt] at h

/-! ## Matching -/

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {i : ℕ} {a : α}, l₁[i]? = some a →
      ∃ b, l₂[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons r _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, by simp, r⟩
  | _, _, .cons _ rest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem? rest h

/-- Matching arguments match pairwise. -/
theorem bindingsList_forall₂ : ∀ (ps ts : List Pattern) (b : List (String × Pattern)),
    bindingsList ps ts = some b → List.Forall₂ (fun p t => ∃ b', bindings p t = some b') ps ts
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, _, h => by simp [bindingsList] at h
  | _ :: _, [], _, h => by simp [bindingsList] at h
  | p :: ps, t :: ts, b, h => by
    rw [bindingsList] at h
    cases hp : bindings p t with
    | none => rw [hp] at h; simp at h
    | some a =>
      cases hps : bindingsList ps ts with
      | none => rw [hp, hps] at h; simp at h
      | some b' => exact List.Forall₂.cons ⟨a, hp⟩ (bindingsList_forall₂ ps ts b' hps)

/-- A template that matches has no collection pattern. -/
theorem bindings_free : ∀ (p s : Pattern) (b : List (String × Pattern)),
    bindings p s = some b → collectionFree p = true := by
  intro p
  induction p using Pattern.inductionOn with
  | hbvar n => intro _ _ _; rfl
  | hfvar x => intro _ _ _; rfl
  | happly c ps ih =>
    intro s b h
    cases s with
    | apply c' ts =>
      rw [bindings] at h
      by_cases hc : c = c'
      · rw [ite_eq_left hc] at h
        have all := bindingsList_forall₂ ps ts b h
        rw [collectionFree_apply]
        intro p hp
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
        obtain ⟨t, -, b', hb⟩ := forall₂_getElem? all hi
        exact ih p hp t b' hb
      · rw [ite_eq_right hc] at h
        simp at h
    | _ => simp [bindings] at h
  | hlambda n p ih =>
    intro s b h
    cases s with
    | lambda m t =>
      rw [bindings] at h
      rw [collectionFree]
      exact ih t b h
    | _ => simp [bindings] at h
  | hmultiLambda n ns p _ => intro s b h; simp [bindings] at h
  | hsubst p q _ _ => intro s b h; simp [bindings] at h
  | hcollection k es rest _ => intro s b h; simp [bindings] at h

/-- A matching template matches at each of its addresses. -/
theorem bindings_at (a : List ℕ) : ∀ (t s u : Pattern) (d : ℕ) (b : List (String × Pattern)),
    bindings t s = some b → subtermAt a t = some (u, d) →
      ∃ v e b', subtermAt a s = some (v, e) ∧ bindings u v = some b' := by
  induction a with
  | nil =>
    intro t s u d b hb h
    simp only [subtermAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨s, 0, b, rfl, hb⟩
  | cons i a ih =>
    intro t s u d b hb h
    cases t with
    | apply c ps =>
      cases s with
      | apply c' ts =>
        rw [bindings] at hb
        by_cases hc : c = c'
        · rw [ite_eq_left hc] at hb
          simp only [subtermAt] at h ⊢
          obtain ⟨p, hp, hs⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨t, ht, b', hpt⟩ := forall₂_getElem? (bindingsList_forall₂ ps ts b hb) hp
          obtain ⟨v, e, b'', hv, huv⟩ := ih p t u d b' hpt hs
          exact ⟨v, e, b'', by rw [ht]; exact hv, huv⟩
        · rw [ite_eq_right hc] at hb
          simp at hb
      | _ => simp [bindings] at hb
    | lambda n t' =>
      cases i with
      | zero =>
        cases s with
        | lambda m s' =>
          rw [bindings] at hb
          simp only [subtermAt] at h ⊢
          obtain ⟨⟨u', d'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          obtain ⟨v, e, b', hv, huv⟩ := ih t' s' _ d' b hb hs
          exact ⟨v, e + 1, b', by rw [hv]; rfl, huv⟩
        | _ => simp [bindings] at hb
      | succ i => simp [subtermAt] at h
    | _ => simp [subtermAt] at h

/-! ## Sites -/

theorem mem_sitesList (T : Table) (here : List ℕ) : ∀ (xs : List Pattern) (j : ℕ) (b : List ℕ),
    b ∈ sitesList T here j xs → ∃ i x, xs[i]? = some x ∧ b ∈ sites T (here ++ [j + i]) x
  | [], _, _, h => by simp [sitesList] at h
  | x :: xs, j, b, h => by
    rw [sitesList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, x, by simp, by simpa using h⟩
    · obtain ⟨i, y, hy, hb⟩ := mem_sitesList T here xs (j + 1) b h
      exact ⟨i + 1, y, by simpa using hy, by rwa [show j + (i + 1) = j + 1 + i by omega]⟩

theorem sitesList_sublist (T : Table) (here : List ℕ) :
    ∀ (xs : List Pattern) (j i : ℕ) (x : Pattern),
      xs[i]? = some x → List.Sublist (sites T (here ++ [j + i]) x) (sitesList T here j xs)
  | [], _, _, _, h => by simp at h
  | y :: ys, j, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [sitesList, Nat.add_zero]
    exact List.sublist_append_left _ _
  | y :: ys, j, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [sitesList, show j + (i + 1) = j + 1 + i by omega]
    exact (sitesList_sublist T here ys (j + 1) i x h).trans (List.sublist_append_right _ _)

/-- The sites of an argument are among the sites of the application. -/
theorem arg_sites_sublist (T : Table) (here : List ℕ) (c : String) (xs : List Pattern) (i : ℕ)
    (x : Pattern) (hx : xs[i]? = some x) :
    List.Sublist (sites T (here ++ [i]) x) (sites T here (.apply c xs)) := by
  have sub := sitesList_sublist T here xs 0 i x hx
  rw [Nat.zero_add] at sub
  rw [sites]
  exact sub.trans (List.sublist_append_right _ _)

/-- **A site addresses an application of a received operation whose image is a collection of its
receiving constructor.** -/
theorem mem_sites (T : Table) : ∀ (t : Pattern) (here b : List ℕ), b ∈ sites T here t →
    ∃ p, b = here ++ p ∧ ∃ h xs d, subtermAt p t = some (.apply h xs, d) ∧
      ((T h).isSome = true ∧ xs.length = 2 ∧ isCollection T h (.apply h xs) = true) := by
  intro t
  induction t using Pattern.inductionOn with
  | hbvar n => intro here b hb; simp [sites] at hb
  | hfvar x => intro here b hb; simp [sites] at hb
  | happly c xs ih =>
    intro here b hb
    rw [sites, List.mem_append] at hb
    rcases hb with hb | hb
    · by_cases cond : (T c).isSome = true ∧ xs.length = 2 ∧ isCollection T c (.apply c xs) = true
      · rw [ite_eq_left cond, List.mem_singleton] at hb
        exact ⟨[], by rw [hb, List.append_nil], c, xs, 0, rfl, cond⟩
      · rw [ite_eq_right cond] at hb
        simp at hb
    · obtain ⟨i, x, hx, hb⟩ := mem_sitesList T here xs 0 b hb
      obtain ⟨p, rfl, h, ys, d, hs, cond⟩ := ih x (List.mem_of_getElem? hx) (here ++ [0 + i]) b hb
      refine ⟨i :: p, by simp, h, ys, d, ?_, cond⟩
      simp only [subtermAt, hx, Option.bind_some]
      exact hs
  | hlambda n body ih =>
    intro here b hb
    rw [sites] at hb
    obtain ⟨p, rfl, h, ys, d, hs, cond⟩ := ih (here ++ [0]) b hb
    refine ⟨0 :: p, by simp, h, ys, d + 1, ?_, cond⟩
    simp [subtermAt, hs]
  | hmultiLambda n ns body _ => intro here b hb; simp [sites] at hb
  | hsubst body repl _ _ => intro here b hb; simp [sites] at hb
  | hcollection k es rest _ => intro here b hb; simp [sites] at hb

/-- The sites of a subterm are among the sites of the term. -/
theorem sites_sublist (T : Table) (a : List ℕ) : ∀ (t u : Pattern) (d : ℕ) (here : List ℕ),
    subtermAt a t = some (u, d) → List.Sublist (sites T (here ++ a) u) (sites T here t) := by
  induction a with
  | nil =>
    intro t u d here h
    simp only [subtermAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | cons i a ih =>
    intro t u d here h
    cases t with
    | apply c xs =>
      simp only [subtermAt] at h
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp h
      have inner := ih x u d (here ++ [i]) hs
      rw [List.append_assoc, List.singleton_append] at inner
      exact inner.trans (arg_sites_sublist T here c xs i x hx)
    | lambda n b =>
      cases i with
      | zero =>
        simp only [subtermAt] at h
        obtain ⟨⟨u', d'⟩, hs, e⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        have inner := ih b _ d' (here ++ [0]) hs
        rw [List.append_assoc, List.singleton_append] at inner
        rw [sites]
        exact inner
      | succ i => simp [subtermAt] at h
    | _ => simp [subtermAt] at h

/-- **The only site of a template**: the application there has two arguments, its image is a
collection of its receiving constructor, and neither argument has a site. -/
theorem single_site (T : Table) (template : Pattern) (a : List ℕ)
    (one : sites T [] template = [a]) (h : String) (ps : List Pattern) (d : ℕ)
    (at_a : subtermAt a template = some (.apply h ps, d)) :
    ∃ p₁ p₂, ps = [p₁, p₂] ∧ (T h).isSome = true ∧ isCollection T h (.apply h ps) = true ∧
      sites T (a ++ [0]) p₁ = [] ∧ sites T (a ++ [1]) p₂ = [] := by
  obtain ⟨p, hp, h', xs, d', hs, isSome, two, coll⟩ :=
    mem_sites T template [] a (by rw [one]; exact List.mem_singleton_self a)
  have hp' : p = a := by simpa using hp.symm
  rw [hp', at_a, Option.some.injEq, Prod.mk.injEq, Pattern.apply.injEq] at hs
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hs
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.mp two
  have sub := sites_sublist T a template _ d [] at_a
  rw [List.nil_append, one, sites, ite_eq_left ⟨isSome, two, coll⟩] at sub
  have len := sub.length_le
  simp only [sitesList, List.length_append, List.length_singleton, List.length_nil,
    Nat.zero_add] at len
  exact ⟨p₁, p₂, rfl, isSome, coll, List.length_eq_zero_iff.mp (by omega),
    List.length_eq_zero_iff.mp (by omega)⟩

/-! ## What a target term contributes -/

theorem splice_cases (r : Reception) (v : Pattern) :
    (r.folds = true ∧ unitTerm r = some v ∧ splice r v = []) ∨ splice r v = [v] ∨
      ∃ l k es, v = .apply l [.collection k es none] ∧ splice r v = es := by
  generalize hs : splice r v = s
  unfold splice at hs
  split_ifs at hs with hf hu
  · exact Or.inl ⟨hf, hu, hs.symm⟩
  · split at hs
    next l k es =>
      split_ifs at hs
      · exact Or.inr (Or.inr ⟨l, k, es, rfl, hs.symm⟩)
      · exact Or.inr (Or.inl hs.symm)
    next => exact Or.inr (Or.inl hs.symm)
  · exact Or.inr (Or.inl hs.symm)

theorem mem_splice {r : Reception} {v e : Pattern} (h : e ∈ splice r v) :
    e = v ∨ ∃ l k es, v = .apply l [.collection k es none] ∧ e ∈ es := by
  rcases splice_cases r v with ⟨-, -, s⟩ | s | ⟨l, k, es, hv, s⟩
  · rw [s] at h; cases h
  · rw [s, List.mem_singleton] at h; exact Or.inl h
  · rw [s] at h; exact Or.inr ⟨l, k, es, hv, h⟩

theorem unitTerm_apply {r : Reception} {v : Pattern} (h : unitTerm r = some v) :
    ∃ u, r.unit = some u ∧ v = .apply u [] := by
  unfold unitTerm at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u, hu, rfl⟩

theorem splice_not_folds {r : Reception} (hf : r.folds = false) (v : Pattern) :
    splice r v = [v] := by
  unfold splice
  rw [ite_eq_right (by simp [hf])]

/-- A term that is neither a constant nor a collection argument contributes itself. -/
theorem splice_single (r : Reception) (v : Pattern) (notUnit : ∀ u, v ≠ .apply u [])
    (notCollection : ∀ l k es, v ≠ .apply l [.collection k es none]) : splice r v = [v] := by
  rcases splice_cases r v with ⟨-, hu, -⟩ | s | ⟨l, k, es, hv, -⟩
  · obtain ⟨u, -, hv⟩ := unitTerm_apply hu
    exact absurd hv (notUnit u)
  · exact s
  · exact absurd hv (notCollection l k es)

theorem mem_arrange {k : CollType} {M : List Pattern} {e : Pattern} (h : e ∈ arrange k M) :
    e ∈ M := by
  cases k with
  | vec => exact h
  | hashBag => exact (sortBy_perm presentLe M).mem_iff.mp h
  | hashSet => exact (sortBy_perm presentLe M).mem_iff.mp ((Routes.mem_squeeze _ e).mp h)

theorem arrange_nil (k : CollType) : arrange k [] = [] := by cases k <;> rfl

theorem arrange_single (k : CollType) (x : Pattern) : arrange k [x] = [x] := by cases k <;> rfl

theorem collapse_cases (r : Reception) (L : List Pattern) :
    (L = [] ∧ collapse r L = (unitTerm r).getD (.apply r.label [.collection r.kind [] none])) ∨
      (∃ e, L = [e] ∧ collapse r L = e) ∨
      (2 ≤ L.length ∧ collapse r L = .apply r.label [.collection r.kind L none]) := by
  rcases L with _ | ⟨e, _ | ⟨e₂, L⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨e, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨by simp, rfl⟩)

/-! ## Images of patterns without collection patterns -/

theorem image_pair (T : Table) (h : String) (r : Reception) (x y : Pattern) (hr : T h = some r) :
    image T (.apply h [x, y]) = assemble r (splice r (image T x) ++ splice r (image T y)) := by
  rw [image, imageList_eq_map, hr]
  rfl

theorem image_other (T : Table) (h : String) (xs : List Pattern)
    (other : ∀ r, T h = some r → xs.length ≠ 2) :
    image T (.apply h xs) = .apply h (xs.map (image T)) := by
  rw [image, imageList_eq_map]
  cases hT : T h with
  | none => rfl
  | some r =>
    have notTwo : xs.length ≠ 2 := other r hT
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · rfl
    · rfl
    · exact absurd rfl notTwo
    · rfl

theorem image_const (T : Table) (u : String) : image T (.apply u []) = .apply u [] := by
  rw [image_other T u [] (fun _ _ h => by simp at h), List.map_nil]

/-- **A collection pattern outside any application**: at the top, or among the members of a
collection argument. -/
inductive Bare : Pattern → Prop
  | top (k : CollType) (es : List Pattern) (rest : Option String) : Bare (.collection k es rest)
  | member (l : String) (k : CollType) (es : List Pattern) (e : Pattern) :
      e ∈ es → Bare e → Bare (.apply l [.collection k es none])

theorem bare_apply {l : String} {vs : List Pattern} :
    Bare (.apply l vs) ↔ ∃ k es e, vs = [.collection k es none] ∧ e ∈ es ∧ Bare e := by
  constructor
  · intro h
    cases h with
    | member _ k es e he hb => exact ⟨k, es, e, rfl, he, hb⟩
  · rintro ⟨k, es, e, rfl, he, hb⟩
    exact .member l k es e he hb

theorem assemble_not_bare (r : Reception) (M : List Pattern) (each : ∀ e ∈ M, ¬ Bare e) :
    ¬ Bare (assemble r M) := by
  have each' : ∀ e ∈ arrange r.kind M, ¬ Bare e := fun e he => each e (mem_arrange he)
  have collection : ∀ L : List Pattern, (∀ e ∈ L, ¬ Bare e) →
      ¬ Bare (.apply r.label [.collection r.kind L none]) := by
    intro L hL hb
    obtain ⟨_, _, e, heq, he, hbe⟩ := bare_apply.mp hb
    simp only [List.cons.injEq, Pattern.collection.injEq, and_true] at heq
    obtain ⟨-, rfl⟩ := heq
    exact hL e he hbe
  rw [assemble]
  by_cases hf : r.folds = true
  · rw [ite_eq_left hf]
    rcases collapse_cases r (arrange r.kind M) with ⟨-, hc⟩ | ⟨e, hL, hc⟩ | ⟨-, hc⟩
    · rw [hc]
      cases hu : unitTerm r with
      | none => exact collection [] (by simp)
      | some w =>
        obtain ⟨u, -, rfl⟩ := unitTerm_apply hu
        intro hb
        change Bare (.apply u []) at hb
        obtain ⟨_, _, _, heq, -, -⟩ := bare_apply.mp hb
        simp at heq
    · rw [hc]
      exact each' e (by rw [hL]; exact List.mem_singleton_self e)
    · rw [hc]
      exact collection _ each'
  · rw [ite_eq_right hf]
    exact collection _ each'

/-- **The image of a pattern without collection patterns has no collection pattern outside an
application.** -/
theorem image_not_bare (T : Table) :
    ∀ q : Pattern, collectionFree q = true → ¬ Bare (image T q) := by
  intro q
  induction q using Pattern.inductionOn with
  | hbvar n => intro _ hb; change Bare (.bvar n) at hb; cases hb
  | hfvar x => intro _ hb; change Bare (.fvar x) at hb; cases hb
  | happly c xs ih =>
    intro free hb
    rw [collectionFree_apply] at free
    have each : ∀ x ∈ xs, ¬ Bare (image T x) := fun x hx => ih x hx (free x hx)
    by_cases pair : ∃ r, T c = some r ∧ xs.length = 2
    · obtain ⟨r, hr, two⟩ := pair
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp two
      rw [image_pair T c r x y hr] at hb
      have spliced : ∀ w e, ¬ Bare w → e ∈ splice r w → ¬ Bare e := by
        intro w e hw hew
        rcases mem_splice hew with rfl | ⟨l, k, es, rfl, hes⟩
        · exact hw
        · exact fun be => hw (.member l k es e hes be)
      refine assemble_not_bare r _ (fun e he => ?_) hb
      rcases List.mem_append.mp he with he | he
      · exact spliced _ e (each x (by simp)) he
      · exact spliced _ e (each y (by simp)) he
    · rw [image_other T c xs (fun r hr two => pair ⟨r, hr, two⟩)] at hb
      obtain ⟨k, es, _, hvs, -, -⟩ := bare_apply.mp hb
      obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp hvs
      exact each x (by simp) (by rw [hx]; exact .top k es none)
  | hlambda n b _ => intro _ hb; change Bare (.lambda none (image T b)) at hb; cases hb
  | hmultiLambda n ns b _ =>
    intro _ hb; change Bare (.multiLambda n [] (image T b)) at hb; cases hb
  | hsubst b x _ _ => intro _ hb; change Bare (.subst (image T b) (image T x)) at hb; cases hb
  | hcollection k es rest _ => intro free; simp [collectionFree] at free

/-- An application of an operation received by a constructor that does not fold, with two
arguments, is a site. -/
theorem nonfolding_site (T : Table) (h : String) (r : Reception) (hr : T h = some r)
    (nf : r.folds = false) (ps : List Pattern) (two : ps.length = 2) (here : List ℕ) :
    sites T here (.apply h ps) ≠ [] := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp two
  have coll : isCollection T h (.apply h [x, y]) = true := by
    unfold isCollection
    rw [hr, image_pair T h r x y hr, assemble, ite_eq_right (by simp [nf])]
    simp
  rw [sites, ite_eq_left ⟨by simp [hr], rfl, coll⟩]
  simp

/-- **A pattern whose image is a collection argument has a site**: the collection is the image of
an application of a received operation, at the pattern or inside one of its arguments. -/
theorem collection_site (T : Table) : ∀ q : Pattern, collectionFree q = true →
    ∀ here : List ℕ, (∃ l k es, image T q = .apply l [.collection k es none]) →
      sites T here q ≠ [] := by
  intro q
  induction q using Pattern.inductionOn with
  | hbvar n => rintro - - ⟨l, k, es, h⟩; simp [image] at h
  | hfvar x => rintro - - ⟨l, k, es, h⟩; simp [image] at h
  | happly c xs ih =>
    rintro free here ⟨l, k, es, himg⟩
    rw [collectionFree_apply] at free
    by_cases pair : ∃ r, T c = some r ∧ xs.length = 2
    · obtain ⟨r, hr, two⟩ := pair
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp two
      have fromMember : ∀ e, e ∈ splice r (image T x) ++ splice r (image T y) →
          (∃ l k es, e = .apply l [.collection k es none]) →
          (∃ l' k' es', image T x = .apply l' [.collection k' es' none]) ∨
            (∃ l' k' es', image T y = .apply l' [.collection k' es' none]) := by
        rintro e he ⟨l₀, k₀, es₀, he₀⟩
        rcases List.mem_append.mp he with he | he
        · left
          rcases mem_splice he with rfl | ⟨l', k', es', hv, -⟩
          · exact ⟨l₀, k₀, es₀, he₀⟩
          · exact ⟨l', k', es', hv⟩
        · right
          rcases mem_splice he with rfl | ⟨l', k', es', hv, -⟩
          · exact ⟨l₀, k₀, es₀, he₀⟩
          · exact ⟨l', k', es', hv⟩
      have split_ : (∃ es', image T (.apply c [x, y]) =
            .apply r.label [.collection r.kind es' none]) ∨
          (∃ l' k' es', image T x = .apply l' [.collection k' es' none]) ∨
          (∃ l' k' es', image T y = .apply l' [.collection k' es' none]) := by
        rw [image_pair T c r x y hr] at himg ⊢
        rw [assemble] at himg ⊢
        by_cases hf : r.folds = true
        · rw [ite_eq_left hf] at himg ⊢
          rcases collapse_cases r (arrange r.kind (splice r (image T x) ++ splice r (image T y)))
            with ⟨-, hc⟩ | ⟨e, hL, hc⟩ | ⟨-, hc⟩
          · rw [hc] at himg ⊢
            cases hu : unitTerm r with
            | none => exact Or.inl ⟨[], rfl⟩
            | some w =>
              obtain ⟨u, -, rfl⟩ := unitTerm_apply hu
              rw [hu] at himg
              simp at himg
          · rw [hc] at himg
            exact Or.inr (fromMember e
              (mem_arrange (by rw [hL]; exact List.mem_singleton_self e)) ⟨l, k, es, himg⟩)
          · rw [hc]
            exact Or.inl ⟨_, rfl⟩
        · rw [ite_eq_right hf]
          exact Or.inl ⟨_, rfl⟩
      rcases split_ with ⟨es', himg'⟩ | ⟨l', k', es', hx⟩ | ⟨l', k', es', hy⟩
      · have coll : isCollection T c (.apply c [x, y]) = true := by
          unfold isCollection
          rw [hr, himg']
          simp
        rw [sites, ite_eq_left ⟨by simp [hr], rfl, coll⟩]
        simp
      · intro hnil
        have sub := arg_sites_sublist T here c [x, y] 0 x (by simp)
        rw [hnil, List.sublist_nil] at sub
        exact ih x (by simp) (free x (by simp)) (here ++ [0]) ⟨l', k', es', hx⟩ sub
      · intro hnil
        have sub := arg_sites_sublist T here c [x, y] 1 y (by simp)
        rw [hnil, List.sublist_nil] at sub
        exact ih y (by simp) (free y (by simp)) (here ++ [1]) ⟨l', k', es', hy⟩ sub
    · rw [image_other T c xs (fun r hr two => pair ⟨r, hr, two⟩)] at himg
      simp only [Pattern.apply.injEq] at himg
      obtain ⟨-, hvs⟩ := himg
      obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp hvs
      exact absurd (by rw [hx]; exact Bare.top k es none)
        (image_not_bare T x (free x (by simp)))
  | hlambda n b _ => rintro - - ⟨l, k, es, h⟩; simp [image] at h
  | hmultiLambda n ns b _ => rintro - - ⟨l, k, es, h⟩; simp [image] at h
  | hsubst b x _ _ => rintro - - ⟨l, k, es, h⟩; simp [image] at h
  | hcollection k es rest _ => intro free; simp [collectionFree] at free

/-! ## Member fields -/

theorem isCollection_image {T : Table} {h : String} {t : Pattern}
    (c : isCollection T h t = true) : ∃ l k es, image T t = .apply l [.collection k es none] := by
  unfold isCollection at c
  split at c
  next r l k es hT himg => exact ⟨l, k, es, himg⟩
  next => simp at c

/-- When a folding constructor absorbs its unit, the rest of the collection comes from one
argument, whose image is then a collection argument. -/
theorem unit_absorbed (r : Reception) (hf : r.folds = true) (u : String) (hu : r.unit = some u)
    (w : Pattern) (l : String) (k : CollType) (es : List Pattern)
    (c : assemble r (splice r w) = .apply l [.collection k es none]) :
    ∃ l k es, w = .apply l [.collection k es none] := by
  have unitT : unitTerm r = some (.apply u []) := by simp [unitTerm, hu]
  rw [assemble, ite_eq_left hf] at c
  rcases splice_cases r w with ⟨-, -, s⟩ | s | ⟨l', k', es', hw, -⟩
  · rw [s, arrange_nil] at c
    change (unitTerm r).getD _ = _ at c
    rw [unitT] at c
    simp at c
  · rw [s, arrange_single] at c
    exact ⟨l, k, es, c⟩
  · exact ⟨l', k', es', hw⟩

/-- **The unit as a member field takes a second site**: when one argument of a site is the unit of
its folding receiving constructor, the image of the other argument is a collection argument. -/
theorem unit_member_collection (T : Table) (h : String) (r : Reception) (hr : T h = some r)
    (hf : r.folds = true) (u : String) (hu : r.unit = some u) (x y : Pattern)
    (coll : isCollection T h (.apply h [x, y]) = true) :
    (x = .apply u [] → ∃ l k es, image T y = .apply l [.collection k es none]) ∧
      (y = .apply u [] → ∃ l k es, image T x = .apply l [.collection k es none]) := by
  have unitSplice : splice r (image T (.apply u [])) = [] := by
    rw [image_const]
    simp [splice, hf, unitTerm, hu]
  obtain ⟨l, k, es, himg⟩ := isCollection_image coll
  rw [image_pair T h r x y hr] at himg
  constructor
  · rintro rfl
    rw [unitSplice, List.nil_append] at himg
    exact unit_absorbed r hf u hu _ l k es himg
  · rintro rfl
    rw [unitSplice, List.append_nil] at himg
    exact unit_absorbed r hf u hu _ l k es himg

theorem contributions_not_folds (T : Table) (r : Reception) (hf : r.folds = false)
    (here : List ℕ) : ∀ s : Pattern, (contributions T r here s).length = 1 := by
  intro s
  cases s with
  | apply h xs =>
    rw [contributions, ite_eq_right (by simp [hf]), List.length_map, splice_not_folds hf]
    rfl
  | _ => rw [contributions, List.length_map, splice_not_folds hf]; rfl

theorem templateField_member {T : Table} {r r' : Reception} {h : String} {ps : List Pattern}
    (hr : T h = some r') (member : templateField T r (.apply h ps) = .member) :
    r'.folds = false := by
  simp only [templateField, hr] at member
  by_cases c : r' = r ∧ r.folds = true ∧ ps.length = 2
  · rw [ite_eq_left c] at member
    cases member
  · rw [ite_eq_right c] at member
    cases hf : r'.folds
    · rfl
    · rw [hf, ite_eq_left rfl] at member
      cases member

/-- An application to images of arguments without collection patterns makes exactly one
contribution, unless it is the unit. -/
theorem splice_apply (T : Table) (r : Reception) (h : String) (ss : List Pattern)
    (free : ∀ x ∈ ss, collectionFree x = true) :
    (splice r (.apply h (ss.map (image T)))).length = 1 ∨ (r.unit = some h ∧ ss = []) := by
  rcases splice_cases r (.apply h (ss.map (image T))) with ⟨-, hu, -⟩ | one | ⟨l, k, es, hv, -⟩
  · obtain ⟨u, hu', hv⟩ := unitTerm_apply hu
    simp only [Pattern.apply.injEq, List.map_eq_nil_iff] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact Or.inr ⟨hu', rfl⟩
  · left
    rw [one]
    rfl
  · exfalso
    simp only [Pattern.apply.injEq] at hv
    obtain ⟨-, hvs⟩ := hv
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.mp hvs
    exact image_not_bare T x (free x (by simp)) (by rw [hx]; exact .top k es none)

/-- **A member field receives one member**: the argument matched by a member field without sites,
an argument without collection patterns, makes exactly one contribution, unless the field is the
unit of a folding receiving constructor. -/
theorem member_contributes (T : Table) (r : Reception) (p s : Pattern)
    (b : List (String × Pattern)) (matched : bindings p s = some b)
    (free : collectionFree s = true) (here : List ℕ) (noSite : sites T here p = [])
    (member : templateField T r p = .member) (here' : List ℕ) :
    (contributions T r here' s).length = 1 ∨
      (r.folds = true ∧ ∃ u, r.unit = some u ∧ p = .apply u []) := by
  by_cases hf : r.folds = true
  swap
  · exact Or.inl (contributions_not_folds T r (by simpa using hf) here' s)
  cases p with
  | fvar x => simp [templateField, Reception.field, hf] at member
  | bvar j =>
    cases s with
    | bvar j' =>
      left
      rw [contributions, List.length_map]
      change (splice r (.bvar j')).length = 1
      rw [splice_single r (.bvar j') (fun u h => by cases h) (fun l k es h => by cases h)]
      rfl
    | _ => simp [bindings] at matched
  | lambda n p' =>
    cases s with
    | lambda m s' =>
      left
      rw [contributions, List.length_map]
      change (splice r (.lambda none (image T s'))).length = 1
      rw [splice_single r _ (fun u h => by cases h) (fun l k es h => by cases h)]
      rfl
    | _ => simp [bindings] at matched
  | apply h ps =>
    cases s with
    | apply h' ss =>
      rw [bindings] at matched
      by_cases hh : h = h'
      swap
      · rw [ite_eq_right hh] at matched
        simp at matched
      rw [ite_eq_left hh] at matched
      subst hh
      have len := (bindingsList_forall₂ ps ss b matched).length_eq
      rw [collectionFree_apply] at free
      have untraced : ¬(T h = some r ∧ r.folds = true ∧ ss.length = 2) := by
        rintro ⟨hr, -, two⟩
        simp [templateField, hr, hf, len, two] at member
      have other : ∀ r', T h = some r' → ss.length ≠ 2 := by
        intro r' hr' two
        exact nonfolding_site T h r' hr' (templateField_member hr' member) ps
          (by rw [len]; exact two) here noSite
      rw [contributions, ite_eq_right untraced, List.length_map, image_other T h ss other]
      rcases splice_apply T r h ss free with h1 | ⟨hu, rfl⟩
      · exact Or.inl h1
      · right
        refine ⟨hf, h, hu, ?_⟩
        rw [List.length_nil, List.length_eq_zero_iff] at len
        rw [len]
    | _ => simp [bindings] at matched
  | multiLambda _ _ _ => simp [bindings] at matched
  | subst _ _ => simp [bindings] at matched
  | collection _ _ _ => simp [bindings] at matched

/-! ## Matching single-site applications fit -/

/-- **A matching single-site rule application fits**: every member field of the occurrence at the
site receives exactly one of its contributions, for a subject without collection patterns. -/
theorem matching_fits (T : Table) (template whole : Pattern) (depth : ℕ) (a : List ℕ)
    (o : Occurrence) (free : collectionFree whole = true)
    (matched : Matches template whole = true) (one : sites T [] template = [a])
    (here : siteOccurrence T template whole depth a = some o) :
    memberFits o.fields (Pack.groups T o) = true := by
  obtain ⟨b, hb⟩ : ∃ b, bindings template whole = some b := by
    unfold Matches at matched
    cases hb : bindings template whole with
    | none => rw [hb] at matched; simp at matched
    | some b => exact ⟨b, rfl⟩
  unfold siteOccurrence at here
  split at here
  next h ps d h' ss inner ht hs =>
    by_cases c : h = h' ∧ ps.length = ss.length
    swap
    · rw [ite_eq_right c] at here
      simp at here
    rw [ite_eq_left c] at here
    obtain ⟨r, hr, ho⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨rfl, plen⟩ := c
    obtain ⟨p₁, p₂, rfl, -, coll, none₁, none₂⟩ := single_site T template a one _ ps d ht
    obtain ⟨s₁, s₂, rfl⟩ := List.length_eq_two.mp plen.symm
    obtain ⟨v, e, b', hv, hbind⟩ := bindings_at a template whole _ d b hb ht
    rw [hs, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    rw [bindings, ite_eq_left rfl] at hbind
    obtain ⟨⟨b₁, hb₁⟩, rest⟩ := List.forall₂_cons.mp (bindingsList_forall₂ _ _ _ hbind)
    obtain ⟨⟨b₂, hb₂⟩, -⟩ := List.forall₂_cons.mp rest
    have freeSite := collectionFree_at a whole _ inner free hs
    rw [collectionFree_apply] at freeSite
    have unit_second : ∀ u, r.folds = true → r.unit = some u →
        p₁ = .apply u [] ∨ p₂ = .apply u [] → False := by
      intro u hf hu which
      obtain ⟨one₁, one₂⟩ := unit_member_collection T _ r hr hf u hu p₁ p₂ coll
      rcases which with w | w
      · exact collection_site T p₂ (bindings_free p₂ s₂ b₂ hb₂) (a ++ [1]) (one₁ w) none₂
      · exact collection_site T p₁ (bindings_free p₁ s₁ b₁ hb₁) (a ++ [0]) (one₂ w) none₁
    have field₁ : templateField T r p₁ = .member → (contributions T r [0] s₁).length = 1 := by
      intro m
      rcases member_contributes T r p₁ s₁ b₁ hb₁ (freeSite s₁ (by simp)) (a ++ [0]) none₁ m [0]
        with h1 | ⟨hf, u, hu, hp⟩
      · exact h1
      · exact (unit_second u hf hu (Or.inl hp)).elim
    have field₂ : templateField T r p₂ = .member → (contributions T r [1] s₂).length = 1 := by
      intro m
      rcases member_contributes T r p₂ s₂ b₂ hb₂ (freeSite s₂ (by simp)) (a ++ [1]) none₂ m [1]
        with h1 | ⟨hf, u, hu, hp⟩
      · exact h1
      · exact (unit_second u hf hu (Or.inr hp)).elim
    subst ho
    rw [memberFits_iff_cards, groups_cards T _ _ _ (binary_sizes T
      ⟨r, depth + inner, [s₁, s₂], [p₁, p₂].map (templateField T r)⟩ s₁ s₂ rfl)]
    simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨field₁, field₂⟩
  next => simp at here

/-! ## Derivations of checked rule applications -/

/-- **The occurrence of a checked rule application**: the occurrence at the only site of a
template that matches a term without collection patterns. -/
def CheckedStep (T : Table) (o : Occurrence) : Prop :=
  ∃ template whole depth a, collectionFree whole = true ∧ Matches template whole = true ∧
    sites T [] template = [a] ∧ siteOccurrence T template whole depth a = some o

/-- The word of a checked rule application is the word of its occurrence. -/
theorem checked_word (T : Table) (template whole : Pattern) (depth : ℕ) (a : List ℕ)
    (o : Occurrence) (matched : Matches template whole = true) (one : sites T [] template = [a])
    (here : siteOccurrence T template whole depth a = some o) :
    ruleWord T template whole depth = some (o.word T) :=
  ruleWord_single T template whole depth a matched one o here

/-- **Through `ruleWordAt`**: a single-site rule that applies at a path of a term without
collection patterns has an occurrence at its site; the application is checked, its word is the
occurrence's word, and the occurrence fits. -/
theorem ruleWordAt_fits (T : Table) (template term : Pattern) (path a : List ℕ) (w : Word)
    (free : collectionFree term = true) (one : sites T [] template = [a])
    (applies : ruleWordAt T template term path = some w) :
    ∃ o, CheckedStep T o ∧ w = o.word T ∧ memberFits o.fields (Pack.groups T o) = true := by
  unfold ruleWordAt at applies
  obtain ⟨⟨whole, depth⟩, hs, hw⟩ := Option.bind_eq_some_iff.mp applies
  have freeWhole := collectionFree_at path term whole depth free hs
  unfold ruleWord at hw
  by_cases matched : Matches template whole = true
  · rw [ite_eq_left matched, one] at hw
    cases ho : siteOccurrence T template whole depth a with
    | none => simp [ho] at hw
    | some o =>
      simp [ho] at hw
      exact ⟨o, ⟨template, whole, depth, a, freeWhole, matched, one, ho⟩, hw.symm,
        matching_fits T template whole depth a o freeWhole matched one ho⟩
  · rw [ite_eq_right matched] at hw
    simp at hw

/-- **A source derivation of checked rule applications**: every step is the occurrence of a
checked rule application. -/
inductive Checked (T : Table) : Source → Prop
  | step (o : Occurrence) (places : List ℕ) (premises : List Source) :
      CheckedStep T o → (∀ q ∈ premises, Checked T q) → Checked T (.step o places premises)

theorem fitsAll_of (T : Table) :
    ∀ qs : List Source, (∀ q ∈ qs, fits T q = true) → fitsAll T qs = true
  | [], _ => rfl
  | q :: qs, h => by
    rw [fitsAll, Bool.and_eq_true]
    exact ⟨h q List.mem_cons_self, fitsAll_of T qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩

/-- **Every source derivation of checked rule applications fits.** -/
theorem checked_fits (T : Table) : ∀ t : Source, Checked T t → fits T t = true := by
  intro t ht
  induction ht with
  | step o places premises c _ ih =>
    rw [fits, Bool.and_eq_true]
    obtain ⟨template, whole, depth, a, free, matched, one, here⟩ := c
    exact ⟨matching_fits T template whole depth a o free matched one here,
      fitsAll_of T premises ih⟩

/-- **Every well-formed source derivation of checked rule applications carries**: from a folding
bag, the derivation its occurrences give carries on the receiving pool, at every depth. -/
theorem checked_carries (T : Table) (root : Occurrence) (bag : root.reception.kind = .hashBag)
    (folds : root.reception.folds = true) (s : Pattern) (places : List ℕ) (premises : List Source)
    (wf : wellFormed T root.reception root.depth s (.step root places premises) = true)
    (checked : Checked T (.step root places premises)) :
    Derivations.carries root.reception.kind (Stages.atPosition T root)
      (Finset.range (size T root)) (own T (.step root places premises)) = true :=
  own_carries T root bag folds s places premises wf (checked_fits T _ checked)

/-- **The translation of a well-formed source derivation of checked rule applications** is the
derivation its occurrences give, and it carries. -/
theorem checked_target_carries (T : Table) (root : Occurrence)
    (bag : root.reception.kind = .hashBag) (folds : root.reception.folds = true) (s : Pattern)
    (places : List ℕ) (premises : List Source)
    (wf : wellFormed T root.reception root.depth s (.step root places premises) = true)
    (checked : Checked T (.step root places premises)) :
    target T root (Finset.range (size T root)) 0 (.step root places premises) =
        own T (.step root places premises) ∧
      Derivations.carries .hashBag (Stages.atPosition T root) (Finset.range (size T root))
        (target T root (Finset.range (size T root)) 0 (.step root places premises)) = true := by
  have fa := root_faithful T root folds s places premises wf
  have fine : fine T root (Finset.range (size T root)) 0 (.step root places premises) = true := by
    rw [range_eq_Ico, fine_eq_fits T root _ s 0 (size T root) wf fa (by omega)]
    exact checked_fits T _ checked
  refine ⟨?_, root_carries T root _ fine⟩
  rw [range_eq_Ico]
  exact target_eq_own T root bag _ s 0 (size T root) wf fa (by omega)

/-! ## A matched application of a declared rule -/

/-- `TwoTags` on `Use(P(Tag(A),Tag(B)))`: the member fields `Tag(x)` and `Tag(y)` bound to
`Tag(A)` and `Tag(B)`. -/
def twoTagsMatchedRoot : Occurrence :=
  ⟨bagOf, 0, [Cases.tag (Cases.c "A"), Cases.tag (Cases.c "B")], [.member, .member]⟩

theorem twoTags_checked : CheckedStep Cases.bag twoTagsMatchedRoot :=
  ⟨Cases.bagRule "TwoTags",
    Cases.use (Cases.p (Cases.tag (Cases.c "A")) (Cases.tag (Cases.c "B"))), 0, [0],
    by decide +kernel, by decide +kernel, by decide +kernel,
    occurrence_eq_of_tuple (by decide +kernel)⟩

/-- **A matched application of a declared rule with two member fields carries**, by
`checked_carries`. -/
theorem twoTags_matched_carries :
    Derivations.carries twoTagsMatchedRoot.reception.kind
      (Stages.atPosition Cases.bag twoTagsMatchedRoot)
      (Finset.range (size Cases.bag twoTagsMatchedRoot))
      (own Cases.bag (.step twoTagsMatchedRoot [] [])) = true :=
  checked_carries Cases.bag twoTagsMatchedRoot rfl rfl
    (Cases.p (Cases.tag (Cases.c "A")) (Cases.tag (Cases.c "B"))) [] [] (by decide +kernel)
    (.step _ _ _ twoTags_checked (by simp))

/-! ## Controls: each hypothesis is needed -/

/-- A template with two sites, `Use(P(Z(),P(x,y)))`, which no rule of `BagACURich` has. -/
def twoSitesTemplate : Pattern :=
  Cases.use (Cases.p (Cases.c "Z") (Cases.p (.fvar "x") (.fvar "y")))

def twoSitesSubject : Pattern :=
  Cases.use (Cases.p (Cases.c "Z") (Cases.p (Cases.c "A") (Cases.c "B")))

/-- **With two sites the unit can be a member field**: the template matches, and the unit `Z()`
receives nothing at the outer site, which does not fit. -/
theorem twoSites_control :
    Matches twoSitesTemplate twoSitesSubject = true ∧ collectionFree twoSitesSubject = true ∧
      sites Cases.bag [] twoSitesTemplate = [[0], [0, 1]] ∧
      (siteOccurrence Cases.bag twoSitesTemplate twoSitesSubject 0 [0]).map
          (fun o => (o.fields, o.sizes Cases.bag, fits Cases.bag (.step o [] []))) =
        some ([.member, .group], [0, 2], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A template that applies the receiving constructor's label, `Use(P(Bag(x),y))`. -/
def collectionTemplate : Pattern := Cases.use (Cases.p (.apply "Bag" [.fvar "x"]) (.fvar "y"))

def collectionSubject : Pattern :=
  Cases.use (Cases.p (.apply "Bag" [.collection .hashBag [Cases.c "A", Cases.c "B"] none])
    (Cases.c "C"))

/-- **A subject with a collection pattern**: the template has one site and matches, and its member
field `Bag(x)` receives the two members of the collection, so the occurrence does not fit. -/
theorem collectionArgument_control :
    Matches collectionTemplate collectionSubject = true ∧
      collectionFree collectionSubject = false ∧
      sites Cases.bag [] collectionTemplate = [[0]] ∧
      (siteOccurrence Cases.bag collectionTemplate collectionSubject 0 [0]).map
          (fun o => (o.fields, o.sizes Cases.bag, fits Cases.bag (.step o [] []))) =
        some ([.member, .group], [2, 1], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested
