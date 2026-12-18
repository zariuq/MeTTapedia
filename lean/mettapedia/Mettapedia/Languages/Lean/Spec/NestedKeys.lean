module

public import Mettapedia.Languages.Lean.Spec.NestedManifest

/-!
# Distinct and active specialization keys, stable over queue growth
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- A key is used only for arguments containing a type under declaration.
Different keys can have the same head, as in a list of lists. -/
structure Keys (E : Env) (src : InductDecl) (rs : List Request) : Prop where
  distinct : (rs.map Request.container).Nodup
  fresh : ∀ r ∈ rs, E.lookup r.temporary = none
  active : ∀ r ∈ rs, r.container.args.any (·.mentions src.typeNames) = true

/-- Previously assigned positions survive every later discovery. -/
structure Growth (E : Env) (src : InductDecl) (xs ys : List Request) : Prop where
  order : xs <+: ys
  keys : Keys E src xs → Keys E src ys

variable {E : Env} {src : InductDecl} {q q' : Queue} {fuel : Nat} {C : Container}

theorem Growth.refl (rs : List Request) : Growth E src rs rs :=
  ⟨⟨[], by simp⟩, id⟩

theorem Growth.trans {xs ys zs : List Request} (g : Growth E src xs ys)
    (h : Growth E src ys zs) : Growth E src xs zs :=
  ⟨g.order.trans h.order, h.keys ∘ g.keys⟩

theorem enqueue_growth {names : List Name}
    (active : C.args.any (·.mentions src.typeNames) = true)
    (h : enqueue E fuel C names q = .ok q') :
    Growth E src q.requests q'.requests := by
  induction names generalizing q with
  | nil => cases h; exact Growth.refl _
  | cons I rest ih =>
    simp only [enqueue] at h
    split at h
    · cases h
    · next new =>
      obtain ⟨⟨n,i⟩, hn, next⟩ := bind_ok.mp h
      refine Growth.trans ?_ (ih next)
      refine ⟨List.prefix_append .., ?_⟩
      intro valid
      constructor
      · rw [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨valid.distinct, by simp, ?_⟩
        intro a ha b hb eq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        obtain rfl := List.mem_singleton.mp hb
        exact new (List.any_eq_true.mpr ⟨r, hr, sameKey_iff.mpr eq.symm⟩)
      · intro r hr
        rcases List.mem_append.mp hr with old | added
        · exact valid.fresh r old
        · obtain rfl := List.mem_singleton.mp added
          exact (nextName_fresh hn).1
      · intro r hr
        rcases List.mem_append.mp hr with old | added
        · exact valid.active r old
        · obtain rfl := List.mem_singleton.mp added
          exact active

/-- The state invariant is closed under the monadic traversal. -/
private def Maintains {α : Type} (E : Env) (src : InductDecl)
    (x : StateT Queue (Except Error) α) : Prop :=
  ∀ {q q' a}, x.run q = .ok (a,q') → Growth E src q.requests q'.requests

private theorem fixed {α : Type} (a : α) : Maintains E src (pure a) := by
  intro q q' b h
  rw [StateT.run_pure] at h
  cases pure_ok.mp h
  exact Growth.refl _

private theorem sequential {α β : Type} {x : StateT Queue (Except Error) α}
    {f : α → StateT Queue (Except Error) β}
    (h : Maintains E src x) (next : ∀ a, Maintains E src (f a)) :
    Maintains E src (x >>= f) := by
  intro q q' b outcome
  rw [StateT.run_bind] at outcome
  obtain ⟨⟨a,mid⟩, first, last⟩ := bind_ok.mp outcome
  exact (h first).trans (next a last)

private theorem register_maintains (active : C.args.any (·.mentions src.typeNames) = true) :
    Maintains E src (register E fuel C) := by
  intro q q' n h
  cases key : resolve q.requests C with
  | ok m =>
    rw [register_reuse key] at h
    cases h
    exact Growth.refl _
  | error err =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,added,_⟩ := register_group key h
    exact enqueue_growth active added

private theorem walk_maintains (k : Nat) (e : Expr) :
    Maintains E src (walk E src (register E fuel) k e) := by
  induction e generalizing k with
  | app f a ihf iha =>
    rw [walk]
    cases occ : occurrence E src k (.app f a) with
    | error err => intro q q' v bad; cases bad
    | ok found =>
      cases found with
      | none => exact sequential (ihf k) fun _ => sequential (iha k) fun _ => fixed _
      | some o =>
        have active := (occurrence_sound occ).2.1
        simp only [List.any_map, Function.comp_def, mentions_liftN] at active
        simp only
        apply sequential (register_maintains (E := E) (fuel := fuel) active)
        intro n
        exact fixed _
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    rw [walk]
    exact sequential (ihA k) fun _ => sequential (ihb (k+1)) fun _ => fixed _
  | letE _ _ _ ihA ihv ihb =>
    rw [walk]
    exact sequential (ihA k) fun _ => sequential (ihv k) fun _ =>
      sequential (ihb (k+1)) fun _ => fixed _
  | proj _ _ _ ih =>
    rw [walk]
    exact sequential (ih k) fun _ => fixed _
  | bvar | const | sort | lit => rw [walk]; exact fixed _

theorem scan_growth {ts : List Telescope} (ok : scan E src fuel ts q = .ok q') :
    Growth E src q.requests q'.requests := by
  induction ts generalizing q with
  | nil => cases ok; exact Growth.refl _
  | cons t ts ih =>
    rw [scan] at ok
    obtain ⟨⟨v,mid⟩, visited, rest⟩ := bind_ok.mp ok
    exact (walk_maintains _ _ visited).trans (ih rest)

theorem close_growth {rs : List Request} {remaining pos : Nat}
    (ok : close E src fuel remaining pos q = .ok rs) :
    Growth E src q.requests rs := by
  induction remaining generalizing q pos with
  | zero =>
    rw [close] at ok
    split at ok
    · cases ok
      exact Growth.refl _
    · contradiction
  | succ remaining ih =>
    rw [close] at ok
    split at ok
    · cases ok
      exact Growth.refl _
    · obtain ⟨_, _, next⟩ := bind_ok.mp ok
      obtain ⟨_, scanned, rest⟩ := bind_ok.mp next
      exact (scan_growth scanned).trans (ih rest)

theorem gather_keys {rs : List Request} (ok : gather E src fuel = .ok rs) : Keys E src rs := by
  obtain ⟨q, scanned, closed⟩ := bind_ok.mp ok
  exact ((scan_growth scanned).trans (close_growth closed)).keys ⟨.nil, by simp, by simp⟩

/-- Every generated row in the result has an actual queue visit at its
final ordinal, including siblings introduced before they were referenced. -/
theorem close_visited {rs : List Request} {remaining pos i : Nat} {r : Request}
    (ok : close E src fuel remaining pos q = .ok rs)
    (after : pos ≤ i) (atRow : rs[i]? = some r) :
    ∃ (before after : Queue) (d : Loaded), before.requests[i]? = some r ∧
      before.requests <+: after.requests ∧ after.requests <+: rs ∧
      load E src r = .ok d ∧ scan E src fuel d.row.ctors before = .ok after := by
  induction remaining generalizing q pos with
  | zero =>
    rw [close] at ok
    split at ok
    · next done =>
      cases ok
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      omega
    · contradiction
  | succ remaining ih =>
    rw [close] at ok
    split at ok
    · next done =>
      cases ok
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      have outside := List.getElem?_eq_none_iff.mp done
      omega
    · next entry here =>
      obtain ⟨d, loaded, next⟩ := bind_ok.mp ok
      obtain ⟨mid, scanned, rest⟩ := bind_ok.mp next
      by_cases thisRow : pos = i
      · subst i
        have first := (scan_growth scanned).order
        have last := (close_growth rest).order
        have eq : entry = r := by
          obtain ⟨tail, extEq⟩ := first.trans last
          rw [← extEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1,
            here] at atRow
          exact Option.some.inj atRow
        subst entry
        exact ⟨q, mid, d, here, first, last, loaded, scanned⟩
      · exact ih rest (by omega)

theorem gather_visited {rs : List Request} {i : Nat} {r : Request}
    (ok : gather E src fuel = .ok rs) (atRow : rs[i]? = some r) :
    ∃ (before after : Queue) (d : Loaded), before.requests[i]? = some r ∧
      before.requests <+: after.requests ∧ after.requests <+: rs ∧
      load E src r = .ok d ∧ scan E src fuel d.row.ctors before = .ok after := by
  obtain ⟨_, _, closed⟩ := bind_ok.mp ok
  exact close_visited closed (Nat.zero_le i) atRow

/-- Distinct structural keys, fresh temporary type names, and a real
dependency on a declared type in every saved argument vector. -/
theorem expand_keys {ext : Bool} {safety : Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion}
    (ok : expand E fuel src ext safety eqL pg = .ok p) :
    (p.copies.map Copy.container).Nodup ∧
    (∀ t ∈ p.auxiliary.types.drop src.ntypes, E.lookup t.name = none) ∧
    ∀ c ∈ p.copies, ∃ a ∈ c.container.args, a.mentions src.typeNames = true := by
  obtain ⟨rs, ds, trace⟩ := expand_trace ok
  have keys := gather_keys trace.discovered
  have eq : p.copies.map Copy.container = rs.map Request.container := by
    rw [trace.copies, List.map_map]
    exact (aligned_maps trace.generated fun _ _ g => g.1.symm).symm
  refine ⟨eq.symm ▸ keys.distinct, ?_, ?_⟩
  · intro t ht
    obtain ⟨d, hd, w⟩ := trace.split.2.forall_exists_r t ht
    obtain ⟨r, hr, _, temp, _⟩ := trace.generated.forall_exists_r d hd
    rw [w.name, temp]
    exact keys.fresh r hr
  · intro c hc
    have mem : c.container ∈ rs.map Request.container := eq ▸ List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨r, hr, same⟩ := List.mem_map.mp mem
    rw [← same]
    exact List.any_eq_true.mp (keys.active r hr)

end Mettapedia.Languages.Lean.Spec.Nested
