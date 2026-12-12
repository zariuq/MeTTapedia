module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.CorrectedAlpha

/-!
# Completeness with residual variables, up to renaming

On the closing fragment the unifier grounds every pattern variable a
continuation reads, and the executable step reproduces each relational
reduct up to alpha (`cstep_complete`). Outside it a read variable may stay
unbound: it is a *residual* name.

With the manuscript's dot an unbound variable is not quoted, and which one
stays unbound depends on how a most general unifier is oriented: for
`for(X <- @0)X | for(Y <- @0)Y` one orientation reads `@Y | Y`, the other
`X | @X`. No renaming relates either reading to the other's
(`manuscript_dot_not_up_to_renaming`).

With the *uniform dot*, the dot of a principal binding list that names every
pattern variable (`uniform`), every pattern variable is quoted, and the
reduct is determined up to renaming of residual names:

* `principal_renaming`: two principal unifiers, of a pair of patterns and of
  its renaming apart, agree up to a renaming of their residual variables that
  is injective on them;
* `cstep_complete_residual`: every relational step of the uniform dot on
  guard-free calculus patterns is matched by an executable reduct `Q'` and a
  renaming `ρ` that fixes every free name of the source, is injective on the
  fresh names of `Q'`, and makes `ρ Q'` alpha-equivalent to the relational
  reduct.

The renaming need not be injective on all names of `Q'`: the relational
rule may pick a residual name that also occurs free in the surrounding
process, which the executable, whose fresh names avoid the whole process,
never does (`residual_meets_context`).

## References

- J. A. Robinson (1965), *"A Machine-Oriented Logic Based on the Resolution
  Principle"*, JACM 12(1), 23–41 (most general unifiers).
- J.-L. Lassez, M. J. Maher & K. Marriott (1988), *"Unification Revisited"*,
  in *Foundations of Deductive Databases and Logic Programming*, Morgan
  Kaufmann, 587–625 (uniqueness of principal/idempotent MGUs up to variable
  renaming).
- F. Baader & W. Snyder (2001), *"Unification Theory"*, in *Handbook of
  Automated Reasoning*, Vol. 1, Ch. 8, 445–532 (MGU domain/range invariants).
- L. G. Meredith & M. Radestock (2005), *"A Reflective Higher-Order Calculus"*,
  ENTCS 141(5), 49–67 (reflective quotation and name-based communication).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm
  (psubst pvars PSubst psubst_congr psubst_comp pcomp firstOrder applyDot_eq lookup_eq_none_of_keys)

/-! ## Structural eliminators & substitution facts -/

private theorem pattern_rec_mem {P : Pattern → Prop}
    (bvar : ∀ n, P (.bvar n))
    (fvar : ∀ x, P (.fvar x))
    (apply : ∀ c args, (∀ q ∈ args, P q) → P (.apply c args))
    (lambda : ∀ nm body, P body → P (.lambda nm body))
    (multiLambda : ∀ n nms body, P body → P (.multiLambda n nms body))
    (subst : ∀ body repl, P body → P repl → P (.subst body repl))
    (collection : ∀ ct elems rest, (∀ q ∈ elems, P q) → P (.collection ct elems rest))
    (p : Pattern) : P p :=
  Pattern.rec (motive_2 := fun ps => ∀ q ∈ ps, P q)
    bvar fvar apply lambda multiLambda subst collection
    (fun _ h => nomatch h)
    (fun _ _ hd tl _ m => (List.mem_cons.mp m).elim (· ▸ hd) (tl _)) p

private theorem calcTerm_rec {P : ∀ p, calcTerm p = true → Prop}
    (fvar : ∀ x, P (.fvar x) rfl)
    (apply : ∀ c args (ha : ∀ q ∈ args, calcTerm q = true),
      (∀ q (m : q ∈ args), P q (ha q m)) → P (.apply c args) (by simpa [calcTerm, calcList_iff] using ha))
    (collection : ∀ ct elems (he : ∀ q ∈ elems, calcTerm q = true),
      (∀ q (m : q ∈ elems), P q (he q m)) → P (.collection ct elems none) (by simpa [calcTerm, calcList_iff] using he))
    (p : Pattern) (hp : calcTerm p = true) : P p hp := by
  induction p using pattern_rec_mem with
  | bvar _ | lambda _ _ _ | multiLambda _ _ _ _ | subst _ _ _ _ => simp [calcTerm] at hp
  | fvar x => exact fvar x
  | apply c args ih =>
      have ha : ∀ q ∈ args, calcTerm q = true := by simpa [calcTerm, calcList_iff] using hp
      exact apply c args ha fun q m => ih q m (ha q m)
  | collection ct elems rest ih =>
      simp only [calcTerm, Bool.and_eq_true, Option.isNone_iff_eq_none, calcList_iff] at hp
      rcases hp with ⟨rfl, hE⟩
      exact collection ct elems hE fun q m => ih q m (hE q m)

theorem mem_pvars_psubst (s : PSubst) (T : Pattern) (x : String) :
    x ∈ pvars (psubst s T) ↔ ∃ w ∈ pvars T, x ∈ pvars ((s w).getD (.fvar w)) := by
  have flatMapIff {ps : List Pattern}
      (ih : ∀ q ∈ ps, x ∈ pvars (psubst s q) ↔ ∃ w ∈ pvars q, x ∈ pvars ((s w).getD (.fvar w))) :
      (∃ r, (∃ q ∈ ps, psubst s q = r) ∧ x ∈ pvars r) ↔
        ∃ w, (∃ q ∈ ps, w ∈ pvars q) ∧ x ∈ pvars ((s w).getD (.fvar w)) :=
    ⟨fun ⟨_, ⟨q, m, rfl⟩, h⟩ => let ⟨w, hw, hx⟩ := (ih q m).mp h; ⟨w, ⟨q, m, hw⟩, hx⟩,
     fun ⟨w, ⟨q, m, hw⟩, hx⟩ => ⟨_, ⟨q, m, rfl⟩, (ih q m).mpr ⟨w, hw, hx⟩⟩⟩
  induction T using pattern_rec_mem with
  | bvar _ | fvar _ => simp [psubst, pvars]
  | apply _ _ ih | collection _ _ _ ih =>
      simp only [psubst, pvars, psubstList_eq_map, pvarsList_eq_flatMap, List.mem_flatMap, List.mem_map]
      exact flatMapIff ih
  | lambda _ _ ih | multiLambda _ _ _ ih => simpa [psubst, pvars] using ih
  | subst _ _ ihb ihr =>
      simp only [psubst, pvars, List.mem_append, ihb, ihr]
      exact ⟨fun h => h.elim (fun ⟨w, hw, hx⟩ => ⟨w, .inl hw, hx⟩) (fun ⟨w, hw, hx⟩ => ⟨w, .inr hw, hx⟩),
        fun ⟨w, hw, hx⟩ => hw.elim (fun h => .inl ⟨w, h, hx⟩) (fun h => .inr ⟨w, h, hx⟩)⟩

theorem map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, _, m => nomatch m
  | _ :: _, same, a, m => by
      simp only [List.map_cons, List.cons.injEq] at same
      exact (List.mem_cons.mp m).elim (fun h => h ▸ same.1) (map_eq_self same.2 a)

/-- A substitution that fixes a pattern fixes each of its variables. -/
theorem psubst_eq_self_vars {s : PSubst} {T : Pattern} (fixes : psubst s T = T) :
    ∀ w ∈ pvars T, (s w).getD (.fvar w) = .fvar w := by
  induction T using pattern_rec_mem with
  | bvar _ => intro _ h; simp [pvars] at h
  | fvar _ => intro _ h; simp only [pvars, List.mem_singleton] at h; exact h ▸ fixes
  | apply _ _ ih =>
      intro w h
      simp only [psubst, psubstList_eq_map, Pattern.apply.injEq, true_and] at fixes
      obtain ⟨q, m, hq⟩ := List.mem_flatMap.mp (by rwa [pvars_apply, pvarsList_eq_flatMap] at h)
      exact ih q m (map_eq_self fixes q m) w hq
  | lambda _ _ ih =>
      intro w h; simp only [psubst, Pattern.lambda.injEq, true_and] at fixes
      exact ih fixes w (by simpa [pvars] using h)
  | multiLambda _ _ _ ih =>
      intro w h; simp only [psubst, Pattern.multiLambda.injEq, true_and] at fixes
      exact ih fixes w (by simpa [pvars] using h)
  | subst _ _ ihb ihr =>
      intro w h; simp only [psubst, Pattern.subst.injEq] at fixes
      simp only [pvars, List.mem_append] at h
      exact h.elim (ihb fixes.1 w) (ihr fixes.2 w)
  | collection _ _ _ ih =>
      intro w h
      simp only [psubst, psubstList_eq_map, Pattern.collection.injEq, true_and, and_true] at fixes
      obtain ⟨q, m, hq⟩ := List.mem_flatMap.mp (by simpa [pvars, pvarsList_eq_flatMap] using h)
      exact ih q m (map_eq_self fixes q m) w hq

/-- A substitution instance that is a variable is an instance of a variable. -/
theorem psubst_eq_fvar {s : PSubst} {T : Pattern} {w : String} (eq : psubst s T = .fvar w) :
    ∃ n, T = .fvar n ∧ (s n).getD (.fvar n) = .fvar w := by
  cases T with
  | fvar n => exact ⟨n, rfl, eq⟩
  | _ => simp [psubst] at eq

theorem pcomp_getD (outer inner : PSubst) (w : String) :
    ((pcomp outer inner) w).getD (.fvar w) = psubst outer ((inner w).getD (.fvar w)) := by
  unfold pcomp; cases inner w <;> rfl

theorem mem_of_lookup_eq_some {bs : Bindings} {x : String} {w : Pattern} (found : bs.lookup x = some w) :
    (x, w) ∈ bs := by
  unfold Bindings.lookup at found
  cases h : bs.find? (fun e => e.1 == x) with
  | none => simp [h] at found
  | some entry =>
      rcases entry with ⟨k, v⟩
      simp only [h, Option.map_some, Option.some.injEq] at found
      have hk := List.find?_some h
      simp only [beq_iff_eq] at hk
      subst hk found; exact List.mem_of_find?_eq_some h

/-- The variables bound by inner guards occur in the process. -/
theorem binders_subset_pvars (A : Pattern) : ∀ w ∈ binders A, w ∈ pvars A := by
  induction A using pattern_rec_mem with
  | bvar _ | fvar _ => intro _ h; simp [binders] at h
  | apply c args ih =>
      intro w h; rw [binders_apply] at h
      split at h
      · by_cases short : args.length < 3
        · rw [bindersFor_short _ short] at h
          obtain ⟨q, m, hq⟩ := List.mem_flatMap.mp h; exact mem_pvars_apply_of m (ih q m w hq)
        · match args, short with
          | [_], s | [_, _], s => simp at s
          | t :: x :: k :: rest, _ =>
              rw [bindersFor_cons3] at h; simp only [List.mem_append] at h
              rcases h with ((inT | inX) | inK) | inRest
              · exact mem_pvars_apply_of (by simp) inT
              · exact mem_pvars_apply_of (by simp) (ih x (by simp) w inX)
              · exact mem_pvars_apply_of (by simp) (ih k (by simp) w inK)
              · obtain ⟨q, m, hq⟩ := List.mem_flatMap.mp inRest
                exact mem_pvars_apply_of (by simp [m]) (ih q (by simp [m]) w hq)
      · obtain ⟨q, m, hq⟩ := List.mem_flatMap.mp h; exact mem_pvars_apply_of m (ih q m w hq)
  | lambda _ _ ih | multiLambda _ _ _ ih => intro w h; simpa [pvars] using ih w (by simpa [binders] using h)
  | subst _ _ ihb ihr =>
      intro w h; simp only [binders, pvars, List.mem_append] at h ⊢; exact h.elim (.inl ∘ ihb w) (.inr ∘ ihr w)
  | collection _ _ _ ih =>
      intro w h; simp only [binders, bindersList_eq_flatMap, List.mem_flatMap] at h
      obtain ⟨q, m, hq⟩ := h; exact mem_pvars_collection_of m (ih q m w hq)

/-- A guard-free process whose variables an environment does not bind is closed. -/
theorem closeIn_guardFree_unbound (g : Pattern) (free : guardFree g = true) :
    ∀ env : List (List String), (∀ w ∈ pvars g, lookupBound env w = none) → closeIn env g = g := by
  induction g using pattern_rec_mem with
  | bvar _ => intro _ _; rfl
  | fvar x => intro env h; simp [closeIn, h x (by simp [pvars])]
  | apply _ args ih =>
      intro env h
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      rw [closeIn_apply, ite_eq_right free.1]
      exact congrArg _ (by conv_rhs => rw [← List.map_id args]
                           exact List.map_congr_left fun q m =>
                             ih q m (free.2 q m) env fun w hw => h w (mem_pvars_apply_of m hw))
  | lambda _ _ ih | multiLambda _ _ _ ih =>
      intro env h; simp [closeIn, ih free env fun w hw => h w (by simpa [pvars] using hw)]
  | subst _ _ ihb ihr =>
      intro env h; simp only [guardFree, Bool.and_eq_true] at free
      simp [closeIn, ihb free.1 env fun w hw => h w (by simp [pvars, hw]),
        ihr free.2 env fun w hw => h w (by simp [pvars, hw])]
  | collection _ elems _ ih =>
      intro env h; simp only [guardFree, guardFreeList_iff] at free
      simp only [closeIn, closeList_eq_map]
      exact congrArg (fun es => Pattern.collection _ es _) (by
        conv_rhs => rw [← List.map_id elems]
        exact List.map_congr_left fun q m =>
          ih q m (free q m) env fun w hw => h w (mem_pvars_collection_of m hw))

/-! ## Principal unifiers of guard-free patterns -/

/-- The values of a principal unifier mention only variables of the two patterns. -/
theorem principal_value_vars {t u : Pattern} {bs : Bindings} (principal : Principal t u bs) :
    ∀ v ∈ pvars t ++ pvars u, ∀ z ∈ pvars (psubst bs.lookup (.fvar v)), z ∈ pvars t ++ pvars u := by
  intro v vIn z zIn
  obtain ⟨σ₀, found⟩ := unify_complete ⟨bs.lookup, principal.solves⟩
  have general := principal.general σ₀.lookup (unify_sound found) (.fvar v)
  by_contra outside
  have none₀ : σ₀.lookup z = none := lookup_eq_none_of_keys (unify_keys found) outside
  have survives : z ∈ pvars (psubst σ₀.lookup (psubst bs.lookup (.fvar v))) :=
    (mem_pvars_psubst _ _ _).mpr ⟨z, zIn, by simp [none₀, pvars]⟩
  rw [general] at survives; simp only [psubst] at survives
  cases h : σ₀.lookup v with
  | none =>
      simp only [h, Option.getD_none, pvars, List.mem_singleton] at survives
      exact outside (survives ▸ vIn)
  | some w =>
      rw [h] at survives
      exact outside (unify_value_vars found (v, w) (mem_of_lookup_eq_some h) z survives)

mutual
/-- Rename the guard constructor: a homomorphism onto guard-free patterns. -/
def eraseGuards : Pattern → Pattern
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply (if c = "MFor" then "MFor#" else c) (eraseGuardsList args)
  | .lambda nm b => .lambda nm (eraseGuards b)
  | .multiLambda k nms b => .multiLambda k nms (eraseGuards b)
  | .subst b r => .subst (eraseGuards b) (eraseGuards r)
  | .collection ct elems rest => .collection ct (eraseGuardsList elems) rest
def eraseGuardsList : List Pattern → List Pattern
  | [] => []
  | p :: ps => eraseGuards p :: eraseGuardsList ps
end

theorem eraseGuardsList_eq_map (ps : List Pattern) : eraseGuardsList ps = ps.map eraseGuards := by
  induction ps with | nil => rfl | cons _ _ ih => simp [eraseGuardsList, ih]

theorem guardFree_eraseGuards (T : Pattern) : guardFree (eraseGuards T) = true := by
  induction T using pattern_rec_mem with
  | bvar _ | fvar _ => rfl
  | apply c _ ih =>
      simp only [eraseGuards, eraseGuardsList_eq_map, guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq,
        guardFreeList_iff, List.mem_map]
      exact ⟨by split <;> simp_all, fun _ ⟨q, m, h⟩ => h ▸ ih q m⟩
  | lambda _ _ ih | multiLambda _ _ _ ih => simpa [eraseGuards, guardFree] using ih
  | subst _ _ ihb ihr => simp [eraseGuards, guardFree, ihb, ihr]
  | collection _ _ _ ih =>
      simp only [eraseGuards, eraseGuardsList_eq_map, guardFree, guardFreeList_iff, List.mem_map]
      exact fun _ ⟨q, m, h⟩ => h ▸ ih q m

theorem eraseGuards_of_guardFree (T : Pattern) (free : guardFree T = true) : eraseGuards T = T := by
  induction T using pattern_rec_mem with
  | bvar _ | fvar _ => rfl
  | apply _ args ih =>
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      simp only [eraseGuards, ite_eq_right free.1, eraseGuardsList_eq_map]
      exact congrArg _ (by conv_rhs => rw [← List.map_id args]
                           exact List.map_congr_left fun q m => ih q m (free.2 q m))
  | lambda _ _ ih | multiLambda _ _ _ ih => simp [eraseGuards, ih free]
  | subst _ _ ihb ihr =>
      simp only [guardFree, Bool.and_eq_true] at free; simp [eraseGuards, ihb free.1, ihr free.2]
  | collection _ elems _ ih =>
      simp only [guardFree, guardFreeList_iff] at free
      simp only [eraseGuards, eraseGuardsList_eq_map]
      exact congrArg (fun es => Pattern.collection _ es _) (by
        conv_rhs => rw [← List.map_id elems]
        exact List.map_congr_left fun q m => ih q m (free q m))

theorem eraseGuards_psubst (s : PSubst) (T : Pattern) :
    eraseGuards (psubst s T) = psubst (fun x => (s x).map eraseGuards) (eraseGuards T) := by
  induction T using pattern_rec_mem with
  | bvar _ => rfl
  | fvar x => cases h : s x <;> simp [psubst, eraseGuards, h]
  | apply _ _ ih =>
      simp only [psubst, eraseGuards, psubstList_eq_map, eraseGuardsList_eq_map, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | lambda _ _ ih | multiLambda _ _ _ ih => simp [psubst, eraseGuards, ih]
  | subst _ _ ihb ihr => simp [psubst, eraseGuards, ihb, ihr]
  | collection _ _ _ ih =>
      simp only [psubst, eraseGuards, psubstList_eq_map, eraseGuardsList_eq_map, List.map_map]
      exact congrArg (fun es => Pattern.collection _ es _) (List.map_congr_left ih)

theorem guardFree_of_psubst (s : PSubst) (T : Pattern) (free : guardFree (psubst s T) = true) :
    guardFree T = true := by
  induction T using pattern_rec_mem with
  | bvar _ | fvar _ => rfl
  | apply _ _ ih =>
      simp only [psubst, psubstList_eq_map, guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq,
        guardFreeList_iff, List.mem_map] at free ⊢
      exact ⟨free.1, fun q m => ih q m (free.2 _ ⟨q, m, rfl⟩)⟩
  | lambda _ _ ih | multiLambda _ _ _ ih => exact ih (by simpa [psubst, guardFree] using free)
  | subst _ _ ihb ihr =>
      simp only [psubst, guardFree, Bool.and_eq_true] at free ⊢; exact ⟨ihb free.1, ihr free.2⟩
  | collection _ _ _ ih =>
      simp only [psubst, psubstList_eq_map, guardFree, guardFreeList_iff, List.mem_map] at free ⊢
      exact fun q m => ih q m (free _ ⟨q, m, rfl⟩)

/-- The values of a principal unifier of guard-free patterns are guard-free:
erasing the guard constructor of a unifier's values gives another unifier,
which absorbs the principal one. -/
theorem principal_value_guardFree {t u : Pattern} {bs : Bindings} (principal : Principal t u bs)
    (freeT : guardFree t = true) (freeU : guardFree u = true) (v : String) :
    guardFree (psubst bs.lookup (.fvar v)) = true := by
  let τ : PSubst := fun x => some (eraseGuards (psubst bs.lookup (.fvar x)))
  have agree (p) : psubst τ p = psubst (fun x => (bs.lookup x).map eraseGuards) p :=
    psubst_getD_congr (fun x => by cases h : bs.lookup x <;> simp [τ, psubst, h, eraseGuards]) p
  have unifies : psubst τ t = psubst τ u := by
    rw [agree, agree, ← eraseGuards_of_guardFree t freeT, ← eraseGuards_of_guardFree u freeU,
      ← eraseGuards_psubst, ← eraseGuards_psubst, principal.solves]
  apply guardFree_of_psubst τ
  rw [principal.general τ unifies (.fvar v)]
  simp [τ, psubst, guardFree_eraseGuards]

/-! ## Principal unifiers agree up to renaming -/

/-- The variable a renaming sends to `w`, if any. -/
def preimage (vs : List String) (ρo : String → String) (w : String) : String :=
  match vs.find? (fun v => ρo v = w) with
  | some v => v
  | none => w

theorem preimage_apply {vs : List String} {ρo : String → String}
    (inj : ∀ a ∈ vs, ∀ b ∈ vs, ρo a = ρo b → a = b) {v : String} (member : v ∈ vs) :
    preimage vs ρo (ρo v) = v := by
  unfold preimage
  cases found : vs.find? (fun v' => decide (ρo v' = ρo v)) with
  | none => exact absurd (List.find?_eq_none.mp found v member) (by simp)
  | some v' =>
      have same := List.find?_some found
      exact inj v' (List.mem_of_find?_eq_some found) v member (decide_eq_true_eq.mp same)

/-- **Principal unifiers are unique up to renaming residual variables.** A
principal unifier of two patterns and a principal unifier of their renaming
by `ρo`, injective on their variables, read each variable alike up to one
renaming `ρ` of the residual variables. `ρ` moves only names of the renamed
patterns and is injective on the variables of the renamed unifier's values. -/
theorem principal_renaming {t u : Pattern} {bs : Bindings} (principal : Principal t u bs)
    (ρo : String → String) (inj : ∀ a ∈ pvars t ++ pvars u, ∀ b ∈ pvars t ++ pvars u, ρo a = ρo b → a = b)
    {σ : Bindings} (opened : Principal (rename ρo t) (rename ρo u) σ) :
    ∃ ρ : String → String,
      (∀ w, w ∉ pvars (rename ρo t) ++ pvars (rename ρo u) → ρ w = w) ∧
      (∀ v ∈ pvars t ++ pvars u,
        psubst bs.lookup (.fvar v) = rename ρ (psubst σ.lookup (.fvar (ρo v)))) ∧
      (∀ v ∈ pvars t ++ pvars u, ∀ v' ∈ pvars t ++ pvars u,
        ∀ a ∈ pvars (psubst σ.lookup (.fvar (ρo v))), ∀ b ∈ pvars (psubst σ.lookup (.fvar (ρo v'))),
          ρ a = ρ b → a = b) := by
  have mapped : ∀ v ∈ pvars t ++ pvars u, ρo v ∈ pvars (rename ρo t) ++ pvars (rename ρo u) := fun v h => by
    rw [pvars_rename, pvars_rename, ← List.map_append]; exact List.mem_map_of_mem h
  let θ : String → Pattern := fun v => psubst σ.lookup (.fvar (ρo v))
  let τ' : PSubst := fun w =>
    if w ∈ pvars (rename ρo t) ++ pvars (rename ρo u) then
      some (psubst bs.lookup (.fvar (preimage (pvars t ++ pvars u) ρo w)))
    else none
  let θh : PSubst := fun w => if w ∈ pvars t ++ pvars u then some (θ w) else none
  have τ'Opened (p : Pattern) (inside : ∀ v ∈ pvars p, v ∈ pvars t ++ pvars u) :
      psubst τ' (rename ρo p) = psubst bs.lookup p := by
    rw [psubst_rename]
    exact psubst_getD_congr_on fun v h => by
      simp only [τ', psubst, ite_eq_left (mapped v (inside v h)), Option.getD_some, preimage_apply inj (inside v h)]
  have τ'Solves : psubst τ' (rename ρo t) = psubst τ' (rename ρo u) := by
    rw [τ'Opened t (fun _ => List.mem_append_left _), τ'Opened u (fun _ => List.mem_append_right _)]
    exact principal.solves
  have θhSource (p : Pattern) (inside : ∀ v ∈ pvars p, v ∈ pvars t ++ pvars u) :
      psubst θh p = psubst σ.lookup (rename ρo p) := by
    rw [psubst_rename]
    exact psubst_getD_congr_on fun v h => by simp only [θh, θ, psubst, ite_eq_left (inside v h), Option.getD_some]
  have θhSolves : psubst θh t = psubst θh u := by
    rw [θhSource t (fun _ => List.mem_append_left _), θhSource u (fun _ => List.mem_append_right _)]
    exact opened.solves
  have back (v) (vIn : v ∈ pvars t ++ pvars u) : psubst τ' (θ v) = psubst bs.lookup (.fvar v) := by
    rw [show θ v = psubst σ.lookup (.fvar (ρo v)) from rfl, opened.general τ' τ'Solves (.fvar (ρo v))]
    simp only [τ', psubst, ite_eq_left (mapped v vIn), Option.getD_some, preimage_apply inj vIn]
  have forth (v) (vIn : v ∈ pvars t ++ pvars u) : psubst θh (psubst bs.lookup (.fvar v)) = θ v := by
    rw [principal.general θh θhSolves (.fvar v)]; simp only [θh, psubst, ite_eq_left vIn, Option.getD_some]
  have valueVars (v) (vIn : v ∈ pvars t ++ pvars u) (w) (wIn : w ∈ pvars (θ v)) :
      w ∈ pvars (rename ρo t) ++ pvars (rename ρo u) :=
    principal_value_vars opened (ρo v) (mapped v vIn) w wIn
  have toVar (v) (vIn : v ∈ pvars t ++ pvars u) (w) (wIn : w ∈ pvars (θ v)) :
      ∃ n, psubst τ' (.fvar w) = .fvar n ∧ psubst θh (.fvar n) = .fvar w := by
    have fixes : psubst (pcomp θh τ') (θ v) = θ v := by rw [← psubst_comp, back v vIn, forth v vIn]
    exact psubst_eq_fvar (pcomp_getD θh τ' w ▸ psubst_eq_self_vars fixes w wIn)
  let ρ : String → String := fun w =>
    if w ∈ pvars (rename ρo t) ++ pvars (rename ρo u) then
      match psubst τ' (.fvar w) with | .fvar n => n | _ => w
    else w
  have ρOf {v} (vIn : v ∈ pvars t ++ pvars u) {w} (wIn : w ∈ pvars (θ v)) {n}
      (nEq : psubst τ' (.fvar w) = .fvar n) : ρ w = n := by
    simp only [ρ, ite_eq_left (valueVars v vIn w wIn), nEq]
  refine ⟨ρ, fun w h => by simp only [ρ, ite_eq_right h], ?_, ?_⟩
  · intro v vIn
    rw [← back v vIn]; unfold rename
    exact psubst_getD_congr_on fun w wIn => by
      obtain ⟨n, nEq, _⟩ := toVar v vIn w wIn
      show psubst τ' (.fvar w) = .fvar (ρ w); rw [nEq, ρOf vIn wIn nEq]
  · intro v vIn v' v'In a aIn b bIn same
    obtain ⟨na, naEq, naBack⟩ := toVar v vIn a aIn
    obtain ⟨nb, nbEq, nbBack⟩ := toVar v' v'In b bIn
    rw [ρOf vIn aIn naEq, ρOf v'In bIn nbEq] at same; subst same
    exact Pattern.fvar.inj (naBack ▸ nbBack)

/-! ## Opening, substituting and closing with residual values -/

/-- Substituting guard-free values for a frame's variables commutes with
closing, when no inner guard binds a variable of the values: substitute and
close, or close, open the frame with names, and substitute the names. -/
theorem psubst_open_closeIn_residual (names l res : List String) (long : l.length ≤ names.length)
    (θ θ' : PSubst) (A : Pattern) (inCalc : calcTerm A = true) :
    (∀ v ∈ l, v ∉ binders A) → (∀ w ∈ res, w ∉ binders A) →
      ∀ inner : List (List String), (∀ f ∈ inner, ∀ v ∈ l, v ∉ f) → (∀ f ∈ inner, ∀ w ∈ res, w ∉ f) →
      (∀ v ∈ pvars A, v ∈ l → ∃ g, θ v = some g ∧ guardFree g = true ∧ (∀ w ∈ pvars g, w ∈ res) ∧
        θ' (nameOf names l v) = some g) →
      (∀ v ∈ pvars A, v ∉ l → θ v = none) →
      (∀ x ∈ pvars (closeIn (inner ++ [l]) A), (θ' x).getD (.fvar x) = .fvar x) →
      psubst θ' (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar)
          (closeIn (inner ++ [l]) A)) = closeIn inner (psubst θ A) := by
  induction A, inCalc using calcTerm_rec with
  | fvar v =>
      intro _ _ inner innerOk innerRes inL outL closedNone
      cases eqInner : lookupBound inner v with
      | some found =>
          have whole : lookupBound (inner ++ [l]) v = some found := by rw [lookupBound_append, eqInner]
          obtain ⟨f, fIn, vIn⟩ := lookupBound_some_mem eqInner
          have θv : θ v = none := outL v (by simp [pvars]) fun m => innerOk f fIn v m vIn
          simp only [closeIn, whole, instantiateAt_code, ite_eq_right (Nat.ne_of_lt (lookupBound_lt eqInner))]
          simp [psubst, boundCode, θv, closeIn, eqInner]
      | none =>
          by_cases m : v ∈ l
          · obtain ⟨g, θv, freeG, resG, θ'v⟩ := inL v (by simp [pvars]) m
            have whole : lookupBound (inner ++ [l]) v = some (inner.length, l.idxOf v) := by
              rw [lookupBound_append, eqInner, lookupBound_single_mem m]; simp
            simp only [closeIn, whole, instantiateAt_code, ite_true, names_getElem?_nameOf long m,
              Option.map_some, Option.getD_some, psubst, θ'v, θv]
            exact (closeIn_guardFree_unbound g freeG inner fun w wIn =>
              lookupBound_none_of_not_mem fun f fIn => innerRes f fIn w (resG w wIn)).symm
          · have whole : lookupBound (inner ++ [l]) v = none := by
              rw [lookupBound_append, eqInner, lookupBound_single_not_mem m]; simp
            have θv : θ v = none := outL v (by simp [pvars]) m
            have θ'v : (θ' v).getD (.fvar v) = .fvar v := closedNone v (by simp [closeIn, whole, pvars])
            simp only [closeIn, whole, instantiateAt, psubst, θv, Option.getD_none, eqInner]; exact θ'v
  | apply c args _ ih =>
      intro kept keptRes inner innerOk innerRes inL outL closedNone
      have childList (ps : List Pattern) (sub : ∀ q ∈ ps, q ∈ args)
          (kP : ∀ v ∈ l, ∀ q ∈ ps, v ∉ binders q) (kR : ∀ w ∈ res, ∀ q ∈ ps, w ∉ binders q)
          (clP : ∀ q ∈ ps, ∀ x ∈ pvars (closeIn (inner ++ [l]) q), (θ' x).getD (.fvar x) = .fvar x) :
          (ps.map (fun q => psubst θ' (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar)
            (closeIn (inner ++ [l]) q)))) = ps.map (fun q => closeIn inner (psubst θ q)) :=
        List.map_congr_left fun q m => ih q (sub q m) (fun v hv => kP v hv q m) (fun w hw => kR w hw q m)
          inner innerOk innerRes (fun v hv => inL v (mem_pvars_apply_of (sub q m) hv))
          (fun v hv => outL v (mem_pvars_apply_of (sub q m) hv)) (clP q m)
      rw [closeIn_apply] at closedNone
      rw [closeIn_apply, instantiateAt_apply]
      simp only [psubst, psubstList_eq_map]
      rw [closeIn_apply, binders_apply] at *
      by_cases guard : c = "MFor"
      · subst guard; simp only [ite_true] at closedNone kept keptRes ⊢
        by_cases short : args.length < 3
        · rw [bindersFor_short _ short] at kept keptRes
          rcases closeFor_cases (inner ++ [l]) args with ⟨_, eq⟩ | ⟨_, _, _, _, rfl, _⟩
          · rw [eq] at closedNone ⊢; rw [instantiateFor_short _ _ _ (by simpa using short)]
            rcases closeFor_cases inner (args.map (psubst θ)) with ⟨_, eq'⟩ | ⟨_, _, _, _, same, _⟩
            · rw [eq']; simp only [List.map_map]
              exact congrArg _ (childList args (fun _ h => h)
                (fun v hv q m h => kept v hv (List.mem_flatMap.mpr ⟨q, m, h⟩))
                (fun w hw q m h => keptRes w hw (List.mem_flatMap.mpr ⟨q, m, h⟩))
                (fun _ m _ hx => closedNone _ (mem_pvars_apply_of (List.mem_map_of_mem m) hx)))
            · have := congrArg List.length same; simp at this; omega
          · exact absurd short (by simp)
        · match args, short with
          | [_], h | [_, _], h => simp at h
          | t :: x :: k :: rest, _ =>
              rw [bindersFor_cons3] at kept keptRes; simp only [List.mem_append, not_or] at kept keptRes
              rw [closeFor_cons3] at closedNone ⊢; rw [instantiateFor_cons3]
              simp only [List.map_cons]; rw [closeFor_cons3]
              have tFixed : psubst θ t = t := psubst_of_none θ t fun v hv =>
                outL v (mem_pvars_apply_of (by simp) hv) fun vin => (kept v vin).1.1.1 hv
              have tcFixed : psubst θ' (closeIn [frame t] t) = closeIn [frame t] t :=
                Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm.psubst_of_pvars_nil
                  θ' _ (pvars_closed_pattern t)
              have closedAt {q y} (mq : q ∈ closeIn [frame t] t :: closeIn (inner ++ [l]) x ::
                  closeIn (frame t :: (inner ++ [l])) k :: rest.map (closeIn (inner ++ [l]))) (hy : y ∈ pvars q) :
                  (θ' y).getD (.fvar y) = .fvar y := closedNone y (mem_pvars_apply_of mq hy)
              have extInner {S : List String} (hS : ∀ f ∈ inner, ∀ v ∈ S, v ∉ f) (hT : ∀ v ∈ S, v ∉ pvars t) :
                  ∀ f ∈ frame t :: inner, ∀ v ∈ S, v ∉ f := fun f mf v hv =>
                (List.mem_cons.mp mf).elim (fun h m => hT v hv (frame_subset t v (h ▸ m))) (hS f · v hv)
              rw [tFixed, tcFixed]; congr 1
              refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩⟩
              · exact ih x (by simp) (fun v hv => (kept v hv).1.1.2) (fun w hw => (keptRes w hw).1.1.2)
                  inner innerOk innerRes (fun v hv => inL v (mem_pvars_apply_of (by simp) hv))
                  (fun v hv => outL v (mem_pvars_apply_of (by simp) hv)) (fun _ => closedAt (by simp))
              · simpa using ih k (by simp) (fun v hv => (kept v hv).1.2) (fun w hw => (keptRes w hw).1.2)
                  (frame t :: inner) (extInner innerOk fun v hv => (kept v hv).1.1.1)
                  (extInner innerRes fun w hw => (keptRes w hw).1.1.1)
                  (fun v hv => inL v (mem_pvars_apply_of (by simp) hv))
                  (fun v hv => outL v (mem_pvars_apply_of (by simp) hv)) (fun _ => closedAt (by simp))
              · simp only [List.map_map]
                exact childList rest (fun _ m => by simp [m])
                  (fun v hv q m h => (kept v hv).2 (List.mem_flatMap.mpr ⟨q, m, h⟩))
                  (fun w hw q m h => (keptRes w hw).2 (List.mem_flatMap.mpr ⟨q, m, h⟩))
                  (fun _ m _ => closedAt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_map_of_mem m)))))
      · simp only [guard, ite_false] at closedNone kept keptRes ⊢; simp only [List.map_map]
        exact congrArg _ (childList args (fun _ h => h)
          (fun v hv q m h => kept v hv (List.mem_flatMap.mpr ⟨q, m, h⟩))
          (fun w hw q m h => keptRes w hw (List.mem_flatMap.mpr ⟨q, m, h⟩))
          (fun _ m _ hx => closedNone _ (mem_pvars_apply_of (List.mem_map_of_mem m) hx)))
  | collection _ _ _ ih =>
      intro kept keptRes inner innerOk innerRes inL outL closedNone
      simp only [closeIn, closeList_eq_map] at closedNone
      simp only [binders, bindersList_eq_flatMap] at kept keptRes
      simp only [closeIn, closeList_eq_map, instantiateAt, instantiateList_eq_map, psubst,
        psubstList_eq_map, List.map_map]
      exact congrArg (fun es => Pattern.collection _ es _) (List.map_congr_left fun q m =>
        ih q m (fun v hv h => kept v hv (List.mem_flatMap.mpr ⟨q, m, h⟩))
          (fun w hw h => keptRes w hw (List.mem_flatMap.mpr ⟨q, m, h⟩)) inner innerOk innerRes
          (fun v hv => inL v (mem_pvars_collection_of m hv))
          (fun v hv => outL v (mem_pvars_collection_of m hv))
          (fun _ hx => closedNone _ (mem_pvars_collection_of (List.mem_map_of_mem m) hx)))

/-- The names an opened body mentions: its own free names, and the names of
the frame's variables. -/
theorem pvars_instantiate_closeIn (names l : List String) (long : l.length ≤ names.length)
    (A : Pattern) (inCalc : calcTerm A = true) :
    ∀ inner : List (List String), ∀ x ∈ pvars (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar)
        (closeIn (inner ++ [l]) A)), x ∈ pvars (closeIn (inner ++ [l]) A) ∨ ∃ v ∈ l, x = nameOf names l v := by
  induction A, inCalc using calcTerm_rec with
  | fvar v =>
      intro inner x occurs
      cases eqInner : lookupBound inner v with
      | some found =>
          have whole : lookupBound (inner ++ [l]) v = some found := by rw [lookupBound_append, eqInner]
          simp only [closeIn, whole, instantiateAt_code, ite_eq_right (Nat.ne_of_lt (lookupBound_lt eqInner))] at occurs
          simp [boundCode, pvars] at occurs
      | none =>
          by_cases m : v ∈ l
          · have whole : lookupBound (inner ++ [l]) v = some (inner.length, l.idxOf v) := by
              rw [lookupBound_append, eqInner, lookupBound_single_mem m]; simp
            simp only [closeIn, whole, instantiateAt_code, ite_true, names_getElem?_nameOf long m,
              Option.map_some, Option.getD_some, pvars, List.mem_singleton] at occurs
            exact .inr ⟨v, m, occurs⟩
          · have whole : lookupBound (inner ++ [l]) v = none := by
              rw [lookupBound_append, eqInner, lookupBound_single_not_mem m]; simp
            simp only [closeIn, whole, instantiateAt] at occurs
            exact .inl (by simpa [closeIn, whole] using occurs)
  | apply c args _ ih =>
      intro inner x occurs
      rw [closeIn_apply, instantiateAt_apply] at occurs; rw [closeIn_apply]
      have mapStep (hx : x ∈ pvars (.apply c ((args.map (closeIn (inner ++ [l]))).map
          (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar))))) :
          x ∈ pvars (.apply c (args.map (closeIn (inner ++ [l])))) ∨ ∃ v ∈ l, x = nameOf names l v := by
        rw [pvars_apply, pvarsList_eq_flatMap] at hx
        obtain ⟨_, rIn, xIn⟩ := List.mem_flatMap.mp hx
        obtain ⟨_, r'In, rfl⟩ := List.mem_map.mp rIn
        obtain ⟨q, m, rfl⟩ := List.mem_map.mp r'In
        exact (ih q m inner x xIn).imp (mem_pvars_apply_of (List.mem_map_of_mem m)) id
      by_cases guard : c = "MFor"
      · subst guard; simp only [ite_true] at occurs ⊢
        rcases closeFor_cases (inner ++ [l]) args with ⟨short, eq⟩ | ⟨t, y, k, rest, rfl, eq⟩
        · rw [eq] at occurs ⊢; rw [instantiateFor_short _ _ _ (by simpa using short)] at occurs
          exact mapStep occurs
        · rw [eq] at occurs ⊢; rw [instantiateFor_cons3, pvars_apply, pvarsList_eq_flatMap] at occurs
          obtain ⟨_, rIn, xIn⟩ := List.mem_flatMap.mp occurs
          simp only [List.mem_cons, List.mem_map] at rIn
          rcases rIn with rfl | rfl | rfl | ⟨_, ⟨q, m, rfl⟩, rfl⟩
          · rw [pvars_closed_pattern] at xIn; cases xIn
          · exact (ih y (by simp) inner x xIn).imp (mem_pvars_apply_of (by simp)) id
          · exact (ih k (by simp) (frame t :: inner) x (by simpa using xIn)).imp
              (fun own => mem_pvars_apply_of (q := closeIn (frame t :: (inner ++ [l])) k) (by simp) (by simpa using own)) id
          · exact (ih q (by simp [m]) inner x xIn).imp
              (mem_pvars_apply_of (q := closeIn (inner ++ [l]) q)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))))) id
      · simp only [guard, ite_false] at occurs ⊢; exact mapStep occurs
  | collection _ _ _ ih =>
      intro inner x occurs
      simp only [closeIn, closeList_eq_map, instantiateAt, instantiateList_eq_map, pvars,
        pvarsList_eq_flatMap, List.mem_flatMap, List.mem_map] at occurs ⊢
      obtain ⟨_, ⟨_, ⟨q, m, rfl⟩, rfl⟩, xIn⟩ := occurs
      exact (ih q m inner x xIn).imp (fun own => ⟨_, ⟨q, m, rfl⟩, own⟩) id

/-! ## Completeness with residual variables -/

theorem rename_par (g : String → String) (p q : Pattern) :
    rename g (par p q) = par (rename g p) (rename g q) := by
  simp [par, pPar, rename_collection]

theorem rename_pReflect (g : String → String) (x p : Pattern) :
    rename g (pReflect x p) = pReflect (rename g x) (rename g p) := by
  simp [pReflect, rename_apply]

private theorem firstOrder_openWith (ns : List String) (f : List String) {P : Pattern}
    (hP : calcTerm P = true) : firstOrder (openWith ns (closeIn [f] P)) = true :=
  firstOrder_instantiateAt _ (fun i _ eq => by
    cases h : ns[i]? with
    | none => simp [h] at eq
    | some _ => simp only [h, Option.map_some, Option.some.injEq] at eq; subst eq; rfl)
    _ (firstOrder_closeIn P hP _) 0

/-- **COMM completeness with residual variables.** A COMM of the uniform dot
on guard-free calculus patterns is matched by the executable COMM up to a
renaming of residual names: the renaming fixes every name to avoid, and it is
injective on the executable reduct's other names, its fresh residual names. -/
theorem commClosed_complete_residual (avoid : List String) (t u x A B : Pattern) (bs : Bindings)
    (principal : Principal t u bs) (admitted : uniformCalc t A u B bs)
    (fresh : ∀ z ∈ pvars (close (par (pFor t x A) (pFor u x B))), z ∈ avoid) :
    ∃ Q' ∈ commClosed avoid (close (pFor t x A)) (close (pFor u x B)), ∃ ρ : String → String,
      (∀ z ∈ avoid, ρ z = z) ∧
      (∀ a ∈ pvars Q', ∀ b ∈ pvars Q', a ∉ avoid → b ∉ avoid → ρ a = ρ b → a = b) ∧
      AlphaEq (rename ρ Q') (par (applyDot bs A) (applyDot bs B)) := by
  obtain ⟨⟨apart, complete⟩, freeT, freeU, calcT, calcU, calcA, calcB⟩ := admitted
  have closeT : close (pFor t x A) = pFor (closeIn [frame t] t) (close x) (closeIn [frame t] A) := closeIn_pFor [] t x A
  have closeU : close (pFor u x B) = pFor (closeIn [frame u] u) (close x) (closeIn [frame u] B) := closeIn_pFor [] u x B
  have closeWhole : close (par (pFor t x A) (pFor u x B)) =
      par (pFor (closeIn [frame t] t) (close x) (closeIn [frame t] A))
        (pFor (closeIn [frame u] u) (close x) (closeIn [frame u] B)) := by
    unfold close; rw [closeIn_par]; exact congrArg₂ par closeT closeU
  rw [closeT, closeU]
  obtain ⟨openT, longT⟩ := opened_pattern avoid 0 t calcT freeT
  obtain ⟨openU, longU⟩ := opened_pattern avoid (codeCount (closeIn [frame t] t)) u calcU freeU
  have frameT : frame t = pvars t := frame_of_guardFree t freeT
  have frameU : frame u = pvars u := frame_of_guardFree u freeU
  let L := freshNames avoid 0 (codeCount (closeIn [frame t] t))
  let R := freshNames avoid (codeCount (closeIn [frame t] t)) (codeCount (closeIn [frame u] u))
  let gL := nameOf L (frame t)
  let gR := nameOf R (frame u)
  have injL : ∀ a ∈ pvars t, ∀ b ∈ pvars t, gL a = gL b → a = b := by
    rw [← frameT]; exact nameOf_injOn (freshNames_nodup _ _ _) longT
  have injR : ∀ a ∈ pvars u, ∀ b ∈ pvars u, gR a = gR b → a = b := by
    rw [← frameU]; exact nameOf_injOn (freshNames_nodup _ _ _) longU
  have inL : ∀ a ∈ pvars t, gL a ∈ L := fun a m => nameOf_mem longT (frameT ▸ m)
  have inR : ∀ b ∈ pvars u, gR b ∈ R := fun b m => nameOf_mem longU (frameU ▸ m)
  have apartLR : ∀ a ∈ pvars t, ∀ b ∈ pvars u, gL a ≠ gR b := fun a ha b hb eq =>
    freshNames_disjoint (inL a ha) (eq ▸ inR b hb)
  obtain ⟨σ, found⟩ := unify_opened_exists principal gL gR injL injR apartLR
  let ρo : String → String := fun w => if w ∈ pvars t then gL w else gR w
  have ρt : rename ρo t = rename gL t := rename_congr fun w m => by simp [ρo, m]
  have ρu : rename ρo u = rename gR u := rename_congr fun w m => by
    simp [ρo, show w ∉ pvars t from fun h => apart.patterns w h m]
  have openedPrincipal : Principal (rename ρo t) (rename ρo u) σ := by rw [ρt, ρu]; exact unify_principal found
  have injO : ∀ a ∈ pvars t ++ pvars u, ∀ b ∈ pvars t ++ pvars u, ρo a = ρo b → a = b := by
    intro a aIn b bIn same
    by_cases aT : a ∈ pvars t <;> by_cases bT : b ∈ pvars t
    · simp only [ρo, aT, bT, ite_true] at same; exact injL a aT b bT same
    · simp only [ρo, aT, bT, ite_true, ite_false] at same
      exact absurd same (apartLR a aT b ((List.mem_append.mp bIn).resolve_left bT))
    · simp only [ρo, aT, bT, ite_true, ite_false] at same
      exact absurd same.symm (apartLR b bT a ((List.mem_append.mp aIn).resolve_left aT))
    · simp only [ρo, aT, bT, ite_false] at same
      exact injR a ((List.mem_append.mp aIn).resolve_left aT) b ((List.mem_append.mp bIn).resolve_left bT) same
  obtain ⟨ρ, ρFixes, ρReads, ρInj⟩ := principal_renaming principal ρo injO openedPrincipal
  have vsEq : pvars (openPattern L (closeIn [frame t] t)) ++ pvars (openPattern R (closeIn [frame u] u)) =
      pvars (rename ρo t) ++ pvars (rename ρo u) := by rw [openT, openU, ρt, ρu]
  let S := completeBindings (pvars (openPattern L (closeIn [frame t] t)) ++
    pvars (openPattern R (closeIn [frame u] u))) σ
  have avoidOutside : ∀ z ∈ avoid, z ∉ pvars (rename ρo t) ++ pvars (rename ρo u) := by
    intro z hz inside
    rw [ρt, ρu, pvars_rename, pvars_rename] at inside
    rcases List.mem_append.mp inside with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact freshNames_fresh (inL a ha) hz
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h; exact freshNames_fresh (inR b hb) hz
  have ρAvoid : ∀ z ∈ avoid, ρ z = z := fun z hz => ρFixes z (avoidOutside z hz)
  have SReads : ∀ v ∈ pvars t ++ pvars u, S.lookup (ρo v) = some (psubst σ.lookup (.fvar (ρo v))) := by
    intro v vIn
    have mapped : ρo v ∈ pvars (openPattern L (closeIn [frame t] t)) ++
        pvars (openPattern R (closeIn [frame u] u)) := by
      rw [vsEq, pvars_rename, pvars_rename, ← List.map_append]; exact List.mem_map_of_mem vIn
    rw [lookup_completeBindings]; cases h : σ.lookup (ρo v) with
    | some _ => simp [psubst, h]
    | none => simp only; rw [ite_eq_left mapped]; simp [psubst, h]
  have SOutside : ∀ z, z ∉ pvars (rename ρo t) ++ pvars (rename ρo u) → S.lookup z = none := fun z hz => by
    rw [lookup_completeBindings, lookup_eq_none_of_keys openedPrincipal.keys hz, ite_eq_right (vsEq ▸ hz)]
  have inWhole : ∀ z, z ∈ pvars (closeIn [frame t] A) ∨ z ∈ pvars (closeIn [frame u] B) → z ∈ avoid := fun z h =>
    fresh z (by rw [closeWhole, pvars_par, pvars_pFor, pvars_pFor]; rcases h with h | h <;> simp [h])
  have quoted : ∀ v ∈ pvars t ++ pvars u, ∃ b, bs.lookup v = some b ∧
      pcomp (fun x => some (.fvar (ρ x))) (dotOf S) (ρo v) = some (nQuote b) ∧
      guardFree (nQuote b) = true ∧ ∀ w ∈ pvars (nQuote b), w ∈ pvars t ++ pvars u := by
    intro v vIn
    obtain ⟨b, bLookup⟩ := Option.isSome_iff_exists.mp (complete v vIn)
    have bValue : psubst bs.lookup (.fvar v) = b := by simp [psubst, bLookup]
    refine ⟨b, bLookup, ?_, ?_, fun w wIn => principal_value_vars principal v vIn w (bValue ▸ pvars_nQuote b ▸ wIn)⟩
    · simp only [pcomp, dotOf, SReads v vIn, Option.map_some]
      exact congrArg some (congrArg nQuote ((ρReads v vIn).symm.trans bValue))
    · have hf := principal_value_guardFree principal freeT freeU v
      rw [bValue] at hf; simp [nQuote, guardFree, guardFreeList, hf]
  -- Unified side transport (handles both left `(t, A, L)` and right `(u, B, R)` symmetrically).
  have sideBody (ns : List String) (pat body : Pattern)
      (hCalc : calcTerm body = true) (hFrame : frame pat = pvars pat) (hLong : (frame pat).length ≤ ns.length)
      (hSub : ∀ v ∈ pvars pat, v ∈ pvars t ++ pvars u)
      (hKept : ∀ v ∈ pvars pat, v ∉ binders body) (hRes : ∀ w ∈ pvars t ++ pvars u, w ∉ binders body)
      (hOut : ∀ v ∈ pvars body, v ∉ pvars pat → v ∉ pvars t ++ pvars u)
      (hName : ∀ v ∈ pvars pat, ρo v = nameOf ns (frame pat) v)
      (hAvoid : ∀ z ∈ pvars (closeIn [frame pat] body), z ∈ avoid) :
      rename ρ (applyDot S (openWith ns (closeIn [frame pat] body))) = close (applyDot bs body) := by
    rw [applyDot_eq S _ (firstOrder_openWith ns (frame pat) hCalc),
      applyDot_eq bs body (firstOrder_of_calcTerm body hCalc)]
    unfold rename; rw [psubst_comp]
    have hEq := psubst_open_closeIn_residual ns (frame pat) (pvars t ++ pvars u) hLong (dotOf bs)
      (pcomp (fun x => some (.fvar (ρ x))) (dotOf S)) body hCalc (hFrame ▸ hKept) hRes [] (by simp) (by simp)
      (fun v _ m => by
        have mv : v ∈ pvars pat := hFrame ▸ m
        obtain ⟨b, bL, reads, freeB, varsB⟩ := quoted v (hSub v mv)
        exact ⟨nQuote b, by simp [dotOf, bL], freeB, varsB, hName v mv ▸ reads⟩)
      (fun v hv nf => by
        show (bs.lookup v).map nQuote = none
        rw [lookup_eq_none_of_keys (x := v) principal.keys (hOut v hv (hFrame ▸ nf))]; rfl)
      (fun z hz => by
        have zA := hAvoid z (by simpa using hz)
        rw [pcomp_getD]; simp [dotOf, SOutside z (avoidOutside z zA), psubst, ρAvoid z zA])
    simp only [List.length_nil, List.nil_append] at hEq
    exact hEq
  have sideFresh (ns : List String) (pat body : Pattern)
      (hCalc : calcTerm body = true) (hFrame : frame pat = pvars pat) (hLong : (frame pat).length ≤ ns.length)
      (hSub : ∀ v ∈ pvars pat, v ∈ pvars t ++ pvars u)
      (hName : ∀ v ∈ pvars pat, ρo v = nameOf ns (frame pat) v)
      (hAvoid : ∀ z ∈ pvars (closeIn [frame pat] body), z ∈ avoid)
      {a} (ha : a ∈ pvars (applyDot S (openWith ns (closeIn [frame pat] body)))) (aOut : a ∉ avoid) :
      ∃ v ∈ pvars t ++ pvars u, a ∈ pvars (psubst σ.lookup (.fvar (ρo v))) := by
    rw [applyDot_eq S _ (firstOrder_openWith ns (frame pat) hCalc), mem_pvars_psubst] at ha
    obtain ⟨w, wIn, aW⟩ := ha
    rcases pvars_instantiate_closeIn ns (frame pat) hLong body hCalc [] w wIn with own | ⟨v, vF, rfl⟩
    · have wA := hAvoid w (by simpa using own)
      simp [SOutside w (avoidOutside w wA), pvars] at aW; exact absurd (aW ▸ wA) aOut
    · have mv : v ∈ pvars pat := hFrame ▸ vF
      have ls := SReads v (hSub v mv)
      rw [hName v mv] at ls
      simp only [ls, Option.map_some, Option.getD_some, pvars_nQuote] at aW
      exact ⟨v, hSub v mv, hName v mv ▸ aW⟩
  have nameL : ∀ v ∈ pvars t, ρo v = nameOf L (frame t) v := fun v mv => by simp only [ρo, ite_eq_left mv]; rfl
  have nameR : ∀ v ∈ pvars u, ρo v = nameOf R (frame u) v := fun v mv => by
    simp only [ρo, ite_eq_right (fun h => apart.patterns v h mv)]; rfl
  have bodyA := sideBody L t A calcA frameT longT (fun _ => List.mem_append_left _) apart.leftKept
    (fun w m hb => (List.mem_append.mp m).elim (apart.leftKept w · hb) (fun h => apart.rightOutside w h (binders_subset_pvars A w hb)))
    (fun v hv nt h => (List.mem_append.mp h).elim nt (apart.rightOutside v · hv)) nameL (fun z hz => inWhole z (.inl hz))
  have bodyB := sideBody R u B calcB frameU longU (fun _ => List.mem_append_right _) apart.rightKept
    (fun w m hb => (List.mem_append.mp m).elim (fun h => apart.leftOutside w h (binders_subset_pvars B w hb)) (apart.rightKept w · hb))
    (fun v hv nu h => (List.mem_append.mp h).elim (apart.leftOutside v · hv) nu) nameR (fun z hz => inWhole z (.inr hz))
  have freshIn (a) (aIn : a ∈ pvars (applyDot S (openWith L (closeIn [frame t] A))) ++
      pvars (applyDot S (openWith R (closeIn [frame u] B)))) (aOut : a ∉ avoid) :
      ∃ v ∈ pvars t ++ pvars u, a ∈ pvars (psubst σ.lookup (.fvar (ρo v))) :=
    (List.mem_append.mp aIn).elim
      (fun h => sideFresh L t A calcA frameT longT (fun _ => List.mem_append_left _) nameL (fun z hz => inWhole z (.inl hz)) h aOut)
      (fun h => sideFresh R u B calcB frameU longU (fun _ => List.mem_append_right _) nameR (fun z hz => inWhole z (.inr hz)) h aOut)
  refine ⟨par (applyDot S (openWith L (closeIn [frame t] A))) (applyDot S (openWith R (closeIn [frame u] B))),
    ?_, ρ, ρAvoid, ?_, ?_⟩
  · have found' : unify (openPattern L (closeIn [frame t] t)) (openPattern R (closeIn [frame u] u)) = some σ := by
      rw [openT, openU]; exact found
    simp [commClosed, asGuard_pFor, guardFree_closeIn, freeT, freeU, L, R, found']; rfl
  · intro a aIn b bIn aOut bOut same
    rw [pvars_par] at aIn bIn
    obtain ⟨v, vIn, aV⟩ := freshIn a aIn aOut
    obtain ⟨v', v'In, bV⟩ := freshIn b bIn bOut
    exact ρInj v vIn v' v'In a aV b bV same
  · unfold AlphaEq; rw [rename_par, bodyA, bodyB]; unfold close; rw [← closeIn_par]; exact close_close _

/-- **Completeness with residual variables.** Every relational step of the
uniform dot on guard-free calculus patterns is matched by a step of the
closed form, up to a renaming that fixes every name to avoid and is
injective on the fresh names of the executable reduct. -/
theorem stepClosed_complete_residual {P Q : Pattern} (step : Step uniformCalc P Q) :
    ∀ avoid : List String, (∀ z ∈ pvars (close P), z ∈ avoid) →
      ∃ Q' ∈ stepClosed avoid (close P), ∃ ρ : String → String, (∀ z ∈ avoid, ρ z = z) ∧
        (∀ a ∈ pvars Q', ∀ b ∈ pvars Q', a ∉ avoid → b ∉ avoid → ρ a = ρ b → a = b) ∧
        AlphaEq (rename ρ Q') Q := by
  induction step with
  | comm t u x A B bs principal admitted =>
      intro avoid fresh
      obtain ⟨Q', m, rest⟩ := commClosed_complete_residual avoid t u x A B bs principal admitted fresh
      exact ⟨Q', by unfold close; rw [closeIn_par, stepClosed_par]; exact List.mem_append_left _ m, rest⟩
  | parallel R _ ih =>
      intro avoid fresh
      have freshR : ∀ z ∈ pvars (close R), z ∈ avoid := fun z h => fresh z (by
        unfold close at h ⊢; rw [closeIn_par, pvars_par]; exact List.mem_append_right _ h)
      obtain ⟨Q₁, m, ρ, ρAvoid, ρInj, alpha⟩ := ih avoid fun z h => fresh z (by
        unfold close; rw [closeIn_par, pvars_par]; exact List.mem_append_left _ h)
      refine ⟨par Q₁ (close R), ?_, ρ, ρAvoid, ?_, ?_⟩
      · unfold close at m ⊢; rw [closeIn_par, stepClosed_par]; exact List.mem_append_right _ (List.mem_map_of_mem m)
      · intro a aIn b bIn aOut bOut same
        rw [pvars_par] at aIn bIn
        exact ρInj a ((List.mem_append.mp aIn).resolve_right (aOut ∘ freshR a))
          b ((List.mem_append.mp bIn).resolve_right (bOut ∘ freshR b)) aOut bOut same
      · rw [rename_par, rename_of_fixed ρ (close R) fun z h => ρAvoid z (freshR z h)]
        exact AlphaEq.par alpha (alphaEq_close R)
  | congruence before _ after ih =>
      intro avoid fresh
      have same : close _ = close _ := before
      obtain ⟨Q₁, m, ρ, ρAvoid, ρInj, alpha⟩ := ih avoid (same ▸ fresh)
      exact ⟨Q₁, same ▸ m, ρ, ρAvoid, ρInj, alpha.trans after⟩
  | reflect x _ ih =>
      intro avoid fresh
      have freshX : ∀ z ∈ pvars (close x), z ∈ avoid := fun z h => fresh z (by
        unfold close at h ⊢; rw [closeIn_pReflect, pvars_pReflect]; exact List.mem_append_left _ h)
      obtain ⟨Q₁, m, ρ, ρAvoid, ρInj, alpha⟩ := ih avoid fun z h => fresh z (by
        unfold close; rw [closeIn_pReflect, pvars_pReflect]; exact List.mem_append_right _ h)
      refine ⟨pFor (tProc Q₁) (close x) pZero, ?_, ρ, ρAvoid, ?_, ?_⟩
      · unfold close at m ⊢; rw [closeIn_pReflect, stepClosed_reflect]; exact List.mem_map_of_mem m
      · intro a aIn b bIn aOut bOut same
        have shape : pvars (pFor (tProc Q₁) (close x) pZero) = pvars Q₁ ++ pvars (close x) := by
          simp [pvars_pFor, tProc, pZero, pvars, pvars.pvarsList]
        rw [shape, List.mem_append] at aIn bIn
        exact ρInj a (aIn.resolve_right (aOut ∘ freshX a)) b (bIn.resolve_right (bOut ∘ freshX b)) aOut bOut same
      · rw [rename_pFor, rename_of_fixed ρ (close x) fun z h => ρAvoid z (freshX z h)]
        have proc : rename ρ (tProc Q₁) = tProc (rename ρ Q₁) := by simp [tProc, rename_apply]
        rw [show rename ρ pZero = pZero from rfl, proc]
        exact alphaEq_listener alpha (alphaEq_close x)

/-- **Completeness of the corrected step with residual variables**, up to
renaming residual names: the renaming fixes every free name of the source and
is injective on the reduct's fresh names. -/
theorem cstep_complete_residual {P Q : Pattern} (step : Step uniformCalc P Q) :
    ∃ Q' ∈ cstep P, ∃ ρ : String → String, (∀ z ∈ pvars (close P), ρ z = z) ∧
      (∀ a ∈ pvars Q', ∀ b ∈ pvars Q', a ∉ pvars (close P) → b ∉ pvars (close P) → ρ a = ρ b → a = b) ∧
      AlphaEq (rename ρ Q') Q :=
  stepClosed_complete_residual step (pvars (close P)) fun _ h => h

/-! ## Controls -/

namespace ResidualControls

def X : Pattern := .fvar "X"
def Y : Pattern := .fvar "Y"

theorem closeIn_nil_fvar (n : String) : closeIn [] (.fvar n) = .fvar n := rfl

theorem par_injective {a b c d : Pattern} (same : par a b = par c d) : a = c ∧ b = d := by
  simpa [par, pPar] using same

private theorem principal_var_pair (a b : String) (hne : a ≠ b) :
    Principal (.fvar a) (.fvar b) [(a, .fvar b)] := by
  refine ⟨by simp [psubst, Bindings.lookup, hne], fun τ solves p => ?_,
    fun x m => by cases List.mem_singleton.mp m; simp [pvars]⟩
  rw [psubst_comp]
  refine psubst_getD_congr_on fun v _ => ?_
  by_cases h : v = a
  · subst h; simp only [psubst] at solves; simp [pcomp, Bindings.lookup, psubst, solves]
  · simp [pcomp, Bindings.lookup, show (a == v) = false from beq_false_of_ne (Ne.symm h)]

theorem principal_XY : Principal X Y [("X", Y)] := principal_var_pair "X" "Y" (by decide)

theorem principal_YX : Principal X Y [("Y", X)] := by
  refine ⟨by decide +kernel, fun τ solves p => ?_, by decide +kernel⟩
  rw [psubst_comp]
  refine psubst_getD_congr_on fun v _ => ?_
  by_cases h : v = "Y"
  · subst h; simp only [X, Y, psubst] at solves; simp [pcomp, Bindings.lookup, psubst, X, solves]
  · simp [pcomp, Bindings.lookup, show ("Y" == v) = false from beq_false_of_ne (Ne.symm h)]

/-- `for(X <- @0)X | for(Y <- @0)Y`: each input reads its own pattern variable,
and the two variables unify with each other. -/
def twoNames : Proc := par (pFor X demoChan X) (pFor Y demoChan Y)

theorem twoNames_apart : Apart X X Y Y := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- With the orientation `{Y ↦ X}` the manuscript's dot reads `X | @X`. -/
theorem manuscript_dot_reduct : Step conventional twoNames (par X (nQuote X)) := by
  have step := Step.comm (admit := conventional) X Y demoChan X Y [("Y", X)] principal_YX twoNames_apart
  rwa [show par (applyDot [("Y", X)] X) (applyDot [("Y", X)] Y) = par X (nQuote X) by decide +kernel] at step

theorem cstep_twoNames : cstep twoNames = [par (nQuote (.fvar "##")) (nQuote (.fvar "##"))] := by
  decide +kernel

/-- **The manuscript's dot is not determined up to renaming.** The reduct
`X | @X` of the orientation `{Y ↦ X}` is a relational step, and no renaming
of the executable reduct is alpha-equivalent to it: one of its continuations
is not quoted. -/
theorem manuscript_dot_not_up_to_renaming :
    Step conventional twoNames (par X (nQuote X)) ∧
      ∀ Q' ∈ cstep twoNames, ∀ ρ : String → String, ¬ AlphaEq (rename ρ Q') (par X (nQuote X)) := by
  refine ⟨manuscript_dot_reduct, fun Q' m ρ alpha => ?_⟩
  rw [cstep_twoNames, List.mem_singleton] at m; subst m
  unfold AlphaEq close at alpha
  rw [rename_par, closeIn_par, closeIn_par] at alpha
  have first := (par_injective alpha).1
  rw [show rename ρ (nQuote (.fvar "##")) = nQuote (.fvar (ρ "##")) from by simp [nQuote, rename_apply, rename_fvar],
    closeIn_nQuote, closeIn_nil_fvar, show X = Pattern.fvar "X" from rfl, closeIn_nil_fvar] at first
  simp [nQuote] at first

/-- With the uniform dot the same source reads `@Y | @Y`, the executable
reduct with its residual name renamed. -/
theorem uniform_dot_up_to_renaming :
    Step uniformCalc twoNames (par (nQuote Y) (nQuote Y)) ∧
      ∃ Q' ∈ cstep twoNames, AlphaEq (rename (fun w => if w = "##" then "Y" else w) Q') (par (nQuote Y) (nQuote Y)) := by
  refine ⟨?_, _, by rw [cstep_twoNames]; exact List.mem_singleton_self _, by decide +kernel⟩
  have step := Step.comm (admit := uniformCalc) X Y demoChan X Y _ (principal_completeBindings principal_XY)
    ⟨⟨twoNames_apart, complete_completeBindings X Y _⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  rwa [show par (applyDot (completeBindings (pvars X ++ pvars Y) [("X", Y)]) X)
      (applyDot (completeBindings (pvars X ++ pvars Y) [("X", Y)]) Y) = par (nQuote Y) (nQuote Y) by decide +kernel] at step

/-- `(for(X <- @0)X | for(Y <- @0)0) | Y`: the surrounding process has a free
name `Y`, which is also the second input's pattern variable. -/
def contextSource : Proc := par (par (pFor X demoChan X) (pFor Y demoChan pZero)) Y

/-- The relational reduct that reads the residual name as `Y`. -/
def contextReduct : Proc := par (par (nQuote Y) pZero) Y

theorem context_step : Step uniformCalc contextSource contextReduct := by
  have apart : Apart X X Y pZero := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  have step := Step.comm (admit := uniformCalc) X Y demoChan X pZero _ (principal_completeBindings principal_XY)
    ⟨⟨apart, complete_completeBindings X Y _⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [show par (applyDot (completeBindings (pvars X ++ pvars Y) [("X", Y)]) X)
      (applyDot (completeBindings (pvars X ++ pvars Y) [("X", Y)]) pZero) = par (nQuote Y) pZero by decide +kernel] at step
  exact .parallel Y step

theorem cstep_contextSource : cstep contextSource = [par (par (nQuote (.fvar "###")) pZero) Y] := by
  decide +kernel

/-- **A residual name can meet a free name of the context.** The relational
rule may read the residual name as the surrounding process's free `Y`; the
executable reads a fresh name. A renaming that fixes the free names relates
the two, and no renaming injective on the executable reduct's names does. -/
theorem residual_meets_context :
    Step uniformCalc contextSource contextReduct ∧
      (∃ Q' ∈ cstep contextSource, ∃ ρ : String → String, ρ "Y" = "Y" ∧
        AlphaEq (rename ρ Q') contextReduct) ∧
      ∀ Q' ∈ cstep contextSource, ∀ ρ : String → String,
        (∀ a ∈ pvars Q', ∀ b ∈ pvars Q', ρ a = ρ b → a = b) → ¬ AlphaEq (rename ρ Q') contextReduct := by
  refine ⟨context_step, ⟨_, by rw [cstep_contextSource]; exact List.mem_singleton_self _,
    fun w => if w = "###" then "Y" else w, by decide +kernel, by decide +kernel⟩, fun Q' m ρ inj alpha => ?_⟩
  rw [cstep_contextSource, List.mem_singleton] at m; subst m
  unfold AlphaEq close at alpha
  have left : closeIn [] (rename ρ (par (par (nQuote (.fvar "###")) pZero) Y)) =
      par (par (nQuote (.fvar (ρ "###"))) pZero) (.fvar (ρ "Y")) := by
    rw [rename_par, rename_par,
      show rename ρ (nQuote (.fvar "###")) = nQuote (.fvar (ρ "###")) from by simp [nQuote, rename_apply, rename_fvar],
      show rename ρ pZero = pZero from rfl, show rename ρ Y = .fvar (ρ "Y") from rfl,
      closeIn_par, closeIn_par, closeIn_nQuote, closeIn_nil_fvar, closeIn_pZero, closeIn_nil_fvar]
  have right : closeIn [] contextReduct = par (par (nQuote (.fvar "Y")) pZero) (.fvar "Y") := by decide +kernel
  rw [left, right] at alpha
  obtain ⟨inner, second⟩ := par_injective alpha
  have first := (par_injective inner).1
  simp only [nQuote, Pattern.apply.injEq, List.cons.injEq, Pattern.fvar.injEq, and_true, true_and] at first
  simp only [Pattern.fvar.injEq] at second
  exact absurd (inj "###" (by decide +kernel) "Y" (by decide +kernel) (first.trans second.symm)) (by decide)

end ResidualControls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected
