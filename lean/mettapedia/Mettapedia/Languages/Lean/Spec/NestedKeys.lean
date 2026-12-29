module

public import Mettapedia.Languages.Lean.Spec.NestedManifest

/-!
# Distinct and active specialization keys, stable over queue growth

The queue of requested copies grows only by registration, and a registration adds the applications
of all type formers that were declared together with the head of the application it found. So the
requests come in whole groups (`gather_groups`, `expand_groups`), none is there twice, and each has
a type of the declaration among its arguments (`gather_keys`, `expand_keys`).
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

/-- A reflexive and transitive relation that contains every registration of an application with a
type of the declaration among its arguments. -/
private structure Kept (E : Env) (src : InductDecl) (fuel : Nat)
    (R : List Request → List Request → Prop) : Prop where
  refl : ∀ rs, R rs rs
  trans : ∀ {xs ys zs}, R xs ys → R ys zs → R xs zs
  register : ∀ {C : Container}, C.args.any (·.mentions src.typeNames) = true →
    ∀ {q q' : Queue} {n : Name}, (register E fuel C).run q = .ok (n, q') →
      R q.requests q'.requests

/-- The relation holds between the states before and after a computation. -/
private def Maintains {α : Type} (R : List Request → List Request → Prop)
    (x : StateT Queue (Except Error) α) : Prop :=
  ∀ {q q' a}, x.run q = .ok (a,q') → R q.requests q'.requests

variable {R : List Request → List Request → Prop}

private theorem fixed {α : Type} (kept : Kept E src fuel R) (a : α) : Maintains R (pure a) := by
  intro q q' b h
  rw [StateT.run_pure] at h
  cases pure_ok.mp h
  exact kept.refl _

private theorem sequential {α β : Type} (kept : Kept E src fuel R)
    {x : StateT Queue (Except Error) α} {f : α → StateT Queue (Except Error) β}
    (h : Maintains R x) (next : ∀ a, Maintains R (f a)) :
    Maintains R (x >>= f) := by
  intro q q' b outcome
  rw [StateT.run_bind] at outcome
  obtain ⟨⟨a,mid⟩, first, last⟩ := bind_ok.mp outcome
  exact kept.trans (h first) (next a last)

private theorem growth_kept : Kept E src fuel (Growth E src) := by
  refine ⟨Growth.refl, Growth.trans, fun {C} active {q q' n} h => ?_⟩
  cases key : resolve q.requests C with
  | ok m =>
    rw [register_reuse key] at h
    cases h
    exact Growth.refl _
  | error err =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,added,_⟩ := register_group key h
    exact enqueue_growth active added

private theorem walk_maintains (kept : Kept E src fuel R) (k : Nat) (e : Expr) :
    Maintains R (walk E src (register E fuel) k e) := by
  induction e generalizing k with
  | app f a ihf iha =>
    rw [walk]
    cases occ : occurrence E src k (.app f a) with
    | error err => intro q q' v bad; cases bad
    | ok found =>
      cases found with
      | none => exact sequential kept (ihf k) fun _ => sequential kept (iha k) fun _ => fixed kept _
      | some o =>
        have active := (occurrence_sound occ).2.1
        simp only [List.any_map, Function.comp_def, mentions_liftN] at active
        simp only
        apply sequential kept (kept.register active)
        intro n
        exact fixed kept _
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    rw [walk]
    exact sequential kept (ihA k) fun _ => sequential kept (ihb (k+1)) fun _ => fixed kept _
  | letE _ _ _ ihA ihv ihb =>
    rw [walk]
    exact sequential kept (ihA k) fun _ => sequential kept (ihv k) fun _ =>
      sequential kept (ihb (k+1)) fun _ => fixed kept _
  | proj _ _ _ ih =>
    rw [walk]
    exact sequential kept (ih k) fun _ => fixed kept _
  | bvar | const | sort | lit => rw [walk]; exact fixed kept _

private theorem scan_kept (kept : Kept E src fuel R) {ts : List Telescope}
    (ok : scan E src fuel ts q = .ok q') : R q.requests q'.requests := by
  induction ts generalizing q with
  | nil => cases ok; exact kept.refl _
  | cons t ts ih =>
    rw [scan] at ok
    obtain ⟨⟨v,mid⟩, visited, rest⟩ := bind_ok.mp ok
    exact kept.trans (walk_maintains kept _ _ visited) (ih rest)

private theorem close_kept (kept : Kept E src fuel R) {rs : List Request} {remaining pos : Nat}
    (ok : close E src fuel remaining pos q = .ok rs) : R q.requests rs := by
  induction remaining generalizing q pos with
  | zero =>
    rw [close] at ok
    split at ok
    · cases ok
      exact kept.refl _
    · contradiction
  | succ remaining ih =>
    rw [close] at ok
    split at ok
    · cases ok
      exact kept.refl _
    · obtain ⟨_, _, next⟩ := bind_ok.mp ok
      obtain ⟨_, scanned, rest⟩ := bind_ok.mp next
      exact kept.trans (scan_kept kept scanned) (ih rest)

theorem scan_growth {ts : List Telescope} (ok : scan E src fuel ts q = .ok q') :
    Growth E src q.requests q'.requests :=
  scan_kept growth_kept ok

theorem close_growth {rs : List Request} {remaining pos : Nat}
    (ok : close E src fuel remaining pos q = .ok rs) :
    Growth E src q.requests rs :=
  close_kept growth_kept ok

theorem gather_keys {rs : List Request} (ok : gather E src fuel = .ok rs) : Keys E src rs := by
  obtain ⟨q, scanned, closed⟩ := bind_ok.mp ok
  exact ((scan_growth scanned).trans (close_growth closed)).keys ⟨.nil, by simp, by simp⟩

/-! ## The requests come in whole groups -/

/-- The applications of the type formers `all`, at the levels and arguments of `C`. -/
def family (C : Container) (all : List Name) : List Container :=
  all.map fun I => { C with name := I }

/-- A list of applications that consists of whole groups. Each group belongs to an application
whose head is an installed type former, and has an entry for every type former that its record
lists. -/
def Grouped (E : Env) (cs : List Container) : Prop :=
  ∃ gs : List (Container × List Name),
    (∀ g ∈ gs, g.1.name ∈ g.2 ∧ ∃ n U T np ni nn ctors recFlag reflFlag unsafeFlag,
      E.lookup g.1.name =
        some (.inductInfo n U T np ni nn g.2 ctors recFlag reflFlag unsafeFlag)) ∧
    cs = gs.flatMap fun g => family g.1 g.2

private theorem groups_kept : Kept E src fuel fun xs ys =>
    Grouped E (xs.map Request.container) → Grouped E (ys.map Request.container) := by
  refine ⟨fun _ => id, fun first second => second ∘ first, fun {C} _ {q q' n} h => ?_⟩
  cases key : resolve q.requests C with
  | ok m =>
    rw [register_reuse key] at h
    cases h
    exact id
  | error err =>
    obtain ⟨I, U, T, np, ni, nn, all, cs, recFlag, reflFlag, unsafeFlag, look, more, there⟩ :=
      register_group key h
    obtain ⟨added, whole, names, -⟩ := enqueue_order more
    rintro ⟨gs, known, same⟩
    refine ⟨gs ++ [(C, all)], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with old | new
      · exact known g old
      obtain rfl := List.mem_singleton.mp new
      refine ⟨?_, I, U, T, np, ni, nn, cs, recFlag, reflFlag, unsafeFlag, look⟩
      -- the application itself was not requested before, so it is among the added ones
      have here := resolve_sound there
      rw [whole] at here
      rcases List.mem_append.mp here with old | new
      · have found : (q.requests.find? (sameKey C ·.container)).isSome = true :=
          List.find?_isSome.mpr ⟨_, old, sameKey_iff.mpr rfl⟩
        unfold resolve at key
        split at key
        · cases key
        · next absent => simp [absent] at found
      · have entry := List.mem_map_of_mem (f := Request.container) new
        rw [names] at entry
        obtain ⟨J, member, eq⟩ := List.mem_map.mp entry
        have head : J = C.name := congrArg Container.name eq
        change C.name ∈ all
        rwa [← head]
    · rw [whole, List.map_append, same, names, List.flatMap_append, List.flatMap_singleton]
      rfl

theorem gather_groups {rs : List Request} (ok : gather E src fuel = .ok rs) :
    Grouped E (rs.map Request.container) := by
  obtain ⟨q, scanned, closed⟩ := bind_ok.mp ok
  exact close_kept groups_kept closed (scan_kept groups_kept scanned ⟨[], by simp, rfl⟩)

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

theorem Trace.containers {ext : Bool} {safety : Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion} {rs : List Request}
    {ds : List Loaded} (trace : Trace E fuel src ext safety eqL pg p rs ds) :
    p.copies.map Copy.container = rs.map Request.container := by
  rw [trace.copies, List.map_map]
  exact (aligned_maps trace.generated fun _ _ g => g.1.symm).symm

/-- **The copies come in whole groups**: with an application, all type formers are copied that
were declared together with its head, in their order. -/
theorem expand_groups {ext : Bool} {safety : Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion}
    (ok : expand E fuel src ext safety eqL pg = .ok p) :
    Grouped E (p.copies.map Copy.container) := by
  obtain ⟨rs, ds, trace⟩ := expand_trace ok
  rw [trace.containers]
  exact gather_groups trace.discovered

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
  have eq := trace.containers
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
