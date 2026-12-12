module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeWorld
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature

/-! # Generic completeness of `HOLNativeSignature.matchType`

Proves descending structural totality of `HOLNativeSignature.matchType` from a
generic homomorphism witness `TypeHom` (reachable schema row → target row and
variable assignment), together with reflexive totality (`matchType_refl`) and
polymorphic equality-schema licensing (`matchType_eqSchema`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness

open Mettapedia.Languages.OpenTheory
open HOLNativeTermGraph HOLNativeSignature
open HOLNativeHosted (equalitySchema)

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeSignature (requireAt children visit gather)

/-- Generic graph-homomorphism witness for `HOLNativeSignature.matchType`.
Any backward-closed reachable fragment `Reach` starting at `schema` mapped by `f`
with variable substitution `σ` drives `matchType g schema (f schema)` to succeed. -/
structure TypeHom (g : Graph) (schema : Id) (Reach : Id → Prop)
    (f : Id → Id) (σ : Name → Id) : Prop where
  schema_lt : schema < g.types.size
  actual_lt : f schema < g.types.size
  reach_schema : Reach schema
  live : ∀ i, Reach i → i < g.types.size
  var_case : ∀ i n, Reach i → g.types[i]? = some (.var n) →
    f i = σ n ∧ f i < g.types.size
  op_case : ∀ i k xs, Reach i → g.types[i]? = some (.op k xs) →
    g.types[f i]? = some (.op k (xs.map f)) ∧ ∀ x ∈ xs, x < i ∧ Reach x

private structure MatchInv (g : Graph) (schema : Id) (Reach : Id → Prop)
    (f : Id → Id) (σ : Name → Id) (m : Nat) (p : Assignment) : Prop where
  size : p.targets.size = schema + 1
  root : p.target schema = some (f schema)
  targets : ∀ i j, p.target i = some j → Reach i ∧ j = f i
  bindings : ∀ n j, p.bindings.lookup n = some j → j = σ n
  agreed : ∀ i, m ≤ i → i < p.targets.size → ∀ j, p.target i = some j → agreesAt g p i j = true

private theorem edges_same_targets {p q : Assignment}
    (ht : p.targets = q.targets) (i : Id) (xs ys : List Id) :
    edges p i xs ys = edges q i xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp [edges, Assignment.target, ht, ih ys]

private theorem requireAt_preserves {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} {m : Nat} {p : Assignment}
    (inv : MatchInv g schema Reach f σ m p) {x : Id}
    (hxm : x < m) (hxs : x < schema + 1) (hxR : Reach x) :
    ∃ p', requireAt p x (f x) = some p' ∧
      p'.targets.size = schema + 1 ∧
      p'.bindings = p.bindings ∧
      p'.target x = some (f x) ∧
      (∀ i, i ≠ x → p'.target i = p.target i) ∧
      (∀ i j, p.target i = some j → p'.target i = some j) ∧
      (∀ i j, p'.target i = some j → Reach i ∧ j = f i) ∧
      (∀ i, m ≤ i → i < p'.targets.size → ∀ j, p'.target i = some j → agreesAt g p' i j = true) := by
  have hlt : x < p.targets.size := inv.size ▸ hxs
  have hget : p.targets[x]? = some p.targets[x] := Array.getElem?_eq_getElem hlt
  have htar : p.target x = p.targets[x] := by simp [Assignment.target, hget]
  cases hcur : p.targets[x] with
  | none =>
    let p' : Assignment := { p with targets := p.targets.set! x (some (f x)) }
    have hreq : requireAt p x (f x) = some p' := by simp [requireAt, hget, hcur, p']
    have hsz' : p'.targets.size = schema + 1 := by simp [p', inv.size]
    have htx : p'.target x = some (f x) := by
      simp [p', Assignment.target, Array.getElem?_setIfInBounds_self_of_lt hlt]
    have hother : ∀ i, i ≠ x → p'.target i = p.target i := by
      intro i hne
      simp [p', Assignment.target, Array.getElem?_setIfInBounds_ne hne.symm]
    have hret : ∀ i j, p.target i = some j → p'.target i = some j := by
      intro i j hij
      have hne : i ≠ x := by
        intro hix; subst hix; rw [htar, hcur] at hij; cases hij
      rw [hother i hne]; exact hij
    refine ⟨p', hreq, hsz', rfl, htx, hother, hret, ?_, ?_⟩
    · intro i j hij
      by_cases hix : i = x
      · subst hix; rw [htx] at hij; exact ⟨hxR, (Option.some.inj hij).symm⟩
      · rw [hother i hix] at hij; exact inv.targets i j hij
    · intro i him hi j hij
      have hne : i ≠ x := Nat.ne_of_gt (lt_of_lt_of_le hxm him)
      rw [hother i hne] at hij
      have hold := inv.agreed i him (inv.size ▸ hsz' ▸ hi) j hij
      unfold agreesAt at hold ⊢
      cases hk1 : g.types[i]? with
      | none => simp [hk1] at hold
      | some k1 =>
        cases hk2 : g.types[j]? with
        | none => cases k1 <;> simp [hk1, hk2] at hold
        | some k2 =>
          cases k1 with
          | var n => simpa [hk1, hk2, p'] using hold
          | op op1 xs =>
            cases k2 with
            | var _ => simp [hk1, hk2] at hold
            | op op2 ys =>
              simp only [hk1, hk2, Bool.and_eq_true] at hold ⊢
              refine ⟨hold.1, ?_⟩
              have hedge : ∀ (xs' ys' : List Id), edges p i xs' ys' = true → edges p' i xs' ys' = true := by
                intro xs' ys' he
                induction xs' generalizing ys' with
                | nil =>
                  cases ys' with
                  | nil => rfl
                  | cons _ _ => simp [edges] at he
                | cons u us ih =>
                  cases ys' with
                  | nil => simp [edges] at he
                  | cons w ws =>
                    simp only [edges, Bool.and_eq_true, beq_iff_eq] at he ⊢
                    exact ⟨⟨he.1.1, hret u w he.1.2⟩, ih ws he.2⟩
              exact hedge xs ys hold.2
  | some old =>
    have htarSome : p.target x = some old := by rw [htar, hcur]
    have holdEq : old = f x := (inv.targets x old htarSome).2
    subst holdEq
    have hreq : requireAt p x (f x) = some p := by simp [requireAt, hget, hcur, guard]
    exact ⟨p, hreq, inv.size, rfl, htarSome, fun _ _ => rfl, fun _ _ h => h, inv.targets, inv.agreed⟩

private theorem children_preserves {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} {m : Nat} {p : Assignment}
    (inv : MatchInv g schema Reach f σ (m + 1) p) (hm : m ≤ schema)
    {xs : List Id}
    (hxs : ∀ x ∈ xs, x < m ∧ Reach x) :
    ∃ p', children m xs (xs.map f) p = some p' ∧
      p'.targets.size = schema + 1 ∧
      p'.bindings = p.bindings ∧
      (∀ i, m ≤ i → p'.target i = p.target i) ∧
      (∀ i j, p.target i = some j → p'.target i = some j) ∧
      (∀ i j, p'.target i = some j → Reach i ∧ j = f i) ∧
      (∀ i, m + 1 ≤ i → i < p'.targets.size → ∀ j, p'.target i = some j → agreesAt g p' i j = true) ∧
      edges p' m xs (xs.map f) = true := by
  induction xs generalizing p with
  | nil =>
    exact ⟨p, rfl, inv.size, rfl, fun _ _ => rfl, fun _ _ h => h, inv.targets, inv.agreed, rfl⟩
  | cons x rest ih =>
    have hx := hxs x (List.mem_cons_self ..)
    have hxlt : x < m := hx.1
    have hxm1 : x < m + 1 := Nat.lt_succ_of_lt hxlt
    have hxs' : x < schema + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hxlt hm)
    obtain ⟨p1, hreq, hsz1, hbd1, htx1, hoth1, hret1, htar1, hagr1⟩ :=
      requireAt_preserves inv hxm1 hxs' hx.2
    have hschNe : schema ≠ x := Nat.ne_of_gt (lt_of_lt_of_le hxlt hm)
    have inv1 : MatchInv g schema Reach f σ (m + 1) p1 :=
      ⟨hsz1, by rw [hoth1 schema hschNe]; exact inv.root, htar1,
       by rw [hbd1]; exact inv.bindings, hagr1⟩
    obtain ⟨p2, hch, hsz2, hbd2, hge2, hret2, htar2, hagr2, hedge2⟩ :=
      ih inv1 (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    have hfull : children m (x :: rest) ((x :: rest).map f) p = some p2 := by
      simp [children, guard, hxlt, hreq, hch]
    have htx2 : p2.target x = some (f x) := hret2 x (f x) htx1
    refine ⟨p2, hfull, hsz2, hbd2.trans hbd1, ?_, fun i j h => hret2 i j (hret1 i j h),
      htar2, hagr2, ?_⟩
    · intro i him
      have hne : i ≠ x := Nat.ne_of_gt (lt_of_lt_of_le hxlt him)
      rw [hge2 i him, hoth1 i hne]
    · simp [edges, hxlt, htx2, hedge2]

private theorem visit_preserves {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} (hom : TypeHom g schema Reach f σ)
    {m : Nat} {p : Assignment} (hm : m ≤ schema)
    (inv : MatchInv g schema Reach f σ (m + 1) p) :
    ∃ p', visit g p m = some p' ∧ MatchInv g schema Reach f σ m p' := by
  cases htm : p.target m with
  | none =>
    refine ⟨p, by simp [visit, htm], inv.size, inv.root, inv.targets, inv.bindings, ?_⟩
    intro i him hi j hij
    by_cases heq : i = m
    · subst heq; rw [htm] at hij; cases hij
    · exact inv.agreed i (by omega) hi j hij
  | some j =>
    obtain ⟨hmR, rfl⟩ := inv.targets m j htm
    have hmlt : m < g.types.size := hom.live m hmR
    have hshape : g.types[m]? = some g.types[m] := Array.getElem?_eq_getElem hmlt
    cases hk : g.types[m] with
    | var n =>
      rw [hk] at hshape
      obtain ⟨hfmEq, hfmlt⟩ := hom.var_case m n hmR hshape
      have hact : g.types[f m]? = some g.types[f m] := Array.getElem?_eq_getElem hfmlt
      cases hlook : p.bindings.lookup n with
      | none =>
        let p' : Assignment := { p with bindings := (n, f m) :: p.bindings }
        have hvis : visit g p m = some p' := by
          simp [visit, htm, hshape, hact, hlook, p']
        refine ⟨p', hvis, inv.size, inv.root, inv.targets, ?_, ?_⟩
        · intro n' j' hl'
          by_cases hnn : n' = n
          · subst hnn
            simp only [p', List.lookup_cons_self] at hl'
            exact (Option.some.inj hl').symm.trans hfmEq
          · have hne : (n' == n) = false := beq_false_of_ne hnn
            simp only [p', List.lookup, hne] at hl'
            exact inv.bindings n' j' hl'
        · intro i him hi j' hij'
          by_cases heq : i = m
          · subst heq
            have hjEq : j' = f i := Option.some.inj (hij'.symm.trans htm)
            subst hjEq
            simp [agreesAt, hshape, hact, p']
          · have hold := inv.agreed i (by omega) hi j' hij'
            unfold agreesAt at hold ⊢
            cases hk1 : g.types[i]? with
            | none => simp [hk1] at hold
            | some k1 =>
              cases hk2 : g.types[j']? with
              | none => cases k1 <;> simp [hk1, hk2] at hold
              | some k2 =>
                cases k1 with
                | var n' =>
                  simp only [hk1, hk2, beq_iff_eq] at hold ⊢
                  have hnn : n' ≠ n := by
                    intro hsame; subst hsame; rw [hlook] at hold; cases hold
                  have hne : (n' == n) = false := beq_false_of_ne hnn
                  simp [p', List.lookup, hne, hold]
                | op op1 xs =>
                  cases k2 with
                  | var _ => simp [hk1, hk2] at hold
                  | op op2 ys =>
                    have hed := edges_same_targets (p := p') (q := p) rfl i xs ys
                    simpa [hk1, hk2, hed] using hold
      | some old =>
        have holdEq : old = f m := (inv.bindings n old hlook).trans hfmEq.symm
        subst holdEq
        have hvis : visit g p m = some p := by
          simp [visit, htm, hshape, hact, hlook, guard]
        refine ⟨p, hvis, inv.size, inv.root, inv.targets, inv.bindings, ?_⟩
        intro i him hi j' hij'
        by_cases heq : i = m
        · subst heq
          have hjEq : j' = f i := Option.some.inj (hij'.symm.trans htm)
          subst hjEq
          simp [agreesAt, hshape, hact, hlook]
        · exact inv.agreed i (by omega) hi j' hij'
    | op k xs =>
      rw [hk] at hshape
      obtain ⟨hact, hxs⟩ := hom.op_case m k xs hmR hshape
      obtain ⟨p', hch, hsz', hbd', hge', _, htar', hagr', hedge'⟩ :=
        children_preserves inv hm hxs
      have hvis : visit g p m = some p' := by
        simp [visit, htm, hshape, hact, guard, hch]
      refine ⟨p', hvis, hsz', by rw [hge' schema hm]; exact inv.root,
        htar', by rw [hbd']; exact inv.bindings, ?_⟩
      intro i him hi j' hij'
      by_cases heq : i = m
      · subst heq
        have hjEq : j' = f i := by
          rw [hge' i (Nat.le_refl i), htm] at hij'
          exact (Option.some.inj hij').symm
        subst hjEq
        simp [agreesAt, hshape, hact, hedge']
      · exact hagr' i (by omega) hi j' hij'

private theorem reverse_range_succ (m : Nat) :
    (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

private theorem foldlM_visit_preserves {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} (hom : TypeHom g schema Reach f σ)
    (m : Nat) (hm : m ≤ schema + 1) {p : Assignment}
    (inv : MatchInv g schema Reach f σ m p) :
    ∃ p', (List.range m).reverse.foldlM (visit g) p = some p' ∧
      MatchInv g schema Reach f σ 0 p' := by
  induction m generalizing p with
  | zero => exact ⟨p, rfl, inv⟩
  | succ m ih =>
    rw [reverse_range_succ, List.foldlM_cons]
    obtain ⟨p1, hvis, inv1⟩ := visit_preserves hom (Nat.le_of_succ_le_succ hm) inv
    obtain ⟨p2, hfold, inv2⟩ := ih (Nat.le_of_succ_le hm) inv1
    exact ⟨p2, by simp only [Option.bind_eq_bind, hvis, Option.bind_some, hfold], inv2⟩

/-- Stronger specification form of `matchType_of_hom` also exposing exact target
and variable-binding agreement for the computed `Assignment`. -/
theorem matchType_of_hom_spec {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} (hom : TypeHom g schema Reach f σ) :
    ∃ p, matchType g schema (f schema) = some p ∧
      p.target schema = some (f schema) ∧
      (∀ i j, p.target i = some j → Reach i ∧ j = f i) ∧
      (∀ n j, p.bindings.lookup n = some j → j = σ n) := by
  let arr0 : Array (Option Id) := Array.replicate (schema + 1) none
  have hlt0 : schema < arr0.size := by simp [arr0]
  let init : Assignment := ⟨arr0.setIfInBounds schema (some (f schema)), []⟩
  have hreq0 : requireAt ⟨arr0, []⟩ schema (f schema) = some init := by
    have hget0 : arr0[schema]? = some none := by
      rw [Array.getElem?_eq_getElem hlt0]
      simp [arr0]
    simp [requireAt, hget0, init]
  have inv0 : MatchInv g schema Reach f σ (schema + 1) init := by
    refine ⟨by simp [init, arr0], ?_, ?_, by intro _ _ h; simp [init] at h,
      by intro i him hi; simp [init, arr0] at hi; exact False.elim (Nat.not_lt.mpr him hi)⟩
    · simp [init, Assignment.target, Array.getElem?_setIfInBounds_self_of_lt hlt0]
    · intro i j hij
      by_cases his : i = schema
      · subst his
        simp only [init, Assignment.target, Array.getElem?_setIfInBounds_self_of_lt hlt0,
          Option.join_some] at hij
        exact ⟨hom.reach_schema, (Option.some.inj hij).symm⟩
      · have hnone : init.target i = none := by
          simp only [init, Assignment.target, Array.getElem?_setIfInBounds_ne (Ne.symm his)]
          by_cases hi : i < schema + 1
          · rw [Array.getElem?_eq_getElem (by simpa [arr0] using hi)]
            simp [arr0]
          · rw [Array.getElem?_eq_none (by simp [arr0]; exact Nat.le_of_not_lt hi)]
            rfl
        rw [hnone] at hij; cases hij
  obtain ⟨p, hfold, invEnd⟩ := foldlM_visit_preserves hom (schema + 1) (Nat.le_refl _) inv0
  have hgather : gather g schema (f schema) = some p := by
    unfold gather
    simp only [guard, hom.schema_lt, hom.actual_lt, and_self, ite_true,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    change (requireAt ⟨arr0, []⟩ schema (f schema)).bind
      (fun initial => (List.range (schema + 1)).reverse.foldlM (visit g) initial) = some p
    rw [hreq0]
    exact hfold
  have hcons : consistent g p = true := by
    unfold consistent
    apply List.all_eq_true.mpr
    intro i hi
    have hilt : i < p.targets.size := List.mem_range.mp hi
    cases ht : p.target i with
    | none => simp
    | some j => simpa using invEnd.agreed i (Nat.zero_le i) hilt j ht
  exact ⟨p, by simp [matchType, hgather, guard, invEnd.root, hcons],
    invEnd.root, invEnd.targets, invEnd.bindings⟩

/-- Generic structural completeness of `HOLNativeSignature.matchType`. -/
theorem matchType_of_hom {g : Graph} {schema : Id} {Reach : Id → Prop}
    {f : Id → Id} {σ : Name → Id} (hom : TypeHom g schema Reach f σ) :
    ∃ p, matchType g schema (f schema) = some p := by
  obtain ⟨p, hp, _⟩ := matchType_of_hom_spec hom
  exact ⟨p, hp⟩

private theorem unique_type_index {g : Graph} (canon : Canonical g) {i j : Id} {k : TyKey}
    (hi : g.types[i]? = some k) (hj : g.types[j]? = some k) : i = j := by
  have ra : g.types.toList[i]? = some k := by simpa using hi
  have rb : g.types.toList[j]? = some k := by simpa using hj
  obtain ⟨li, ha⟩ := List.getElem?_eq_some_iff.mp ra
  obtain ⟨lj, hb⟩ := List.getElem?_eq_some_iff.mp rb
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (canon.types.rel_getElem_of_lt li lj hlt (ha.trans hb.symm))
  · exact heq
  · exact False.elim (canon.types.rel_getElem_of_lt lj li hgt (hb.trans ha.symm))

/-- Reflexive totality of `matchType`: any live type row matches itself in a
canonical ordered type bank. -/
theorem matchType_refl {g : Graph} (canon : Canonical g) (older : TypeOrder g)
    {schema : Id} (hschema : schema < g.types.size) :
    (matchType g schema schema).isSome = true := by
  let σ : Name → Id := fun n => (g.types.findIdx? (fun k => decide (k = .var n))).getD 0
  have hom : TypeHom g schema (fun i => i < g.types.size) id σ := by
    refine ⟨hschema, hschema, hschema, fun _ h => h, ?_, ?_⟩
    · intro i n hi hget
      refine ⟨?_, hi⟩
      cases hfind : g.types.findIdx? (fun k => decide (k = .var n)) with
      | none =>
        have hmem := Array.mem_of_getElem? hget
        have habs := (Array.findIdx?_eq_none_iff.mp hfind) (.var n) hmem
        simp at habs
      | some j =>
        obtain ⟨hjlt, hjeq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
        have hjget : g.types[j]? = some (.var n) := by
          rw [Array.getElem?_eq_getElem hjlt, of_decide_eq_true hjeq]
        have hij : i = j := unique_type_index canon hget hjget
        simp [σ, hfind, hij]
    · intro i k xs hi hget
      refine ⟨by simpa using hget, ?_⟩
      intro x hx
      have hxi := older i k xs hget x hx
      exact ⟨hxi, lt_trans hxi hi⟩
  obtain ⟨p, hp⟩ := matchType_of_hom hom
  exact Option.isSome_iff_exists.mpr ⟨p, hp⟩

/-- Polymorphic equality totality of `matchType`: any equality type spine
`(ty → (ty → bool))` matches the registered `equalitySchema`. -/
theorem matchType_eqSchema {g : Graph} {reg : Registry}
    (older : TypeOrder g) (heq : equalitySchema g reg = true)
    {ty boolTy midTy eqTy : Id}
    (hty : ty < g.types.size)
    (hbool : g.types[boolTy]? = some (.op g.ops.boolOp []))
    (hmid : g.types[midTy]? = some (.op g.ops.fnOp [ty, boolTy]))
    (heqTy : g.types[eqTy]? = some (.op g.ops.fnOp [ty, midTy])) :
    termLicensed reg g ⟨.const g.ops.eqConst eqTy, eqTy, 0⟩ = true := by
  unfold equalitySchema at heq
  cases hreg : reg.schemes[g.ops.eqConst]? with
  | none => simp [hreg] at heq
  | some schema =>
    simp only [hreg, Option.bind_eq_bind, Option.bind_some] at heq
    cases hs1 : g.types[schema]? with
    | none => simp [hs1] at heq
    | some k1 =>
      cases k1 with
      | var _ => simp [hs1] at heq
      | op fn1 args1 =>
        cases args1 with
        | nil => simp [hs1] at heq
        | cons a r1 =>
          cases r1 with
          | nil => simp [hs1] at heq
          | cons mid r2 =>
            cases r2 with
            | cons _ _ => simp [hs1] at heq
            | nil =>
              simp only [hs1, Option.bind_some] at heq
              cases hs2 : g.types[mid]? with
              | none => simp [hs2] at heq
              | some k2 =>
                cases k2 with
                | var _ => simp [hs2] at heq
                | op fn2 args2 =>
                  cases args2 with
                  | nil => simp [hs2] at heq
                  | cons a' s1 =>
                    cases s1 with
                    | nil => simp [hs2] at heq
                    | cons b s2 =>
                      cases s2 with
                      | cons _ _ => simp [hs2] at heq
                      | nil =>
                        simp only [hs2, Option.bind_some] at heq
                        cases hs3 : g.types[a]? with
                        | none => simp [hs3] at heq
                        | some k3 =>
                          cases k3 with
                          | op _ _ => simp [hs3] at heq
                          | var v =>
                            simp only [hs3, Option.bind_some] at heq
                            cases hs4 : g.types[b]? with
                            | none => simp [hs4] at heq
                            | some k4 =>
                              cases k4 with
                              | var _ => simp [hs4] at heq
                              | op bl args4 =>
                                cases args4 with
                                | cons _ _ => simp [hs4] at heq
                                | nil =>
                                  simp only [hs4, Option.bind_some, Option.pure_def,
                                    Option.getD_some, Bool.and_eq_true, beq_iff_eq] at heq
                                  rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                                  have ha_lt_s : a < schema := older schema _ [a, mid] hs1 a (by simp)
                                  have hmid_lt_s : mid < schema := older schema _ [a, mid] hs1 mid (by simp)
                                  have ha_lt_mid : a < mid := older mid _ [a, b] hs2 a (by simp)
                                  have hb_lt_mid : b < mid := older mid _ [a, b] hs2 b (by simp)
                                  have hab : a ≠ b := by
                                    intro h; subst h; rw [hs3] at hs4; cases hs4
                                  let Reach : Id → Prop := fun i =>
                                    i = schema ∨ i = mid ∨ i = a ∨ i = b
                                  let f : Id → Id := fun i =>
                                    if i = schema then eqTy
                                    else if i = mid then midTy
                                    else if i = a then ty
                                    else if i = b then boolTy
                                    else i
                                  have hfs : f schema = eqTy := by simp [f]
                                  have hfm : f mid = midTy := by
                                    have hne : mid ≠ schema := Nat.ne_of_lt hmid_lt_s
                                    simp [f, hne]
                                  have hfa : f a = ty := by
                                    have h1 : a ≠ schema := Nat.ne_of_lt ha_lt_s
                                    have h2 : a ≠ mid := Nat.ne_of_lt ha_lt_mid
                                    simp [f, h1, h2]
                                  have hfb : f b = boolTy := by
                                    have h1 : b ≠ schema := Nat.ne_of_lt (lt_trans hb_lt_mid hmid_lt_s)
                                    have h2 : b ≠ mid := Nat.ne_of_lt hb_lt_mid
                                    have h3 : b ≠ a := hab.symm
                                    simp [f, h1, h2, h3]
                                  have hom : TypeHom g schema Reach f (fun _ => ty) := by
                                    refine ⟨(Array.getElem?_eq_some_iff.mp hs1).1,
                                      by rw [hfs]; exact (Array.getElem?_eq_some_iff.mp heqTy).1,
                                      Or.inl rfl, ?_, ?_, ?_⟩
                                    · rintro i (rfl | rfl | rfl | rfl)
                                      · exact (Array.getElem?_eq_some_iff.mp hs1).1
                                      · exact (Array.getElem?_eq_some_iff.mp hs2).1
                                      · exact (Array.getElem?_eq_some_iff.mp hs3).1
                                      · exact (Array.getElem?_eq_some_iff.mp hs4).1
                                    · rintro i n (rfl | rfl | rfl | rfl) hget
                                      · rw [hs1] at hget; cases hget
                                      · rw [hs2] at hget; cases hget
                                      · exact ⟨hfa, by rw [hfa]; exact hty⟩
                                      · rw [hs4] at hget; cases hget
                                    · rintro i k xs (rfl | rfl | rfl | rfl) hget
                                      · rw [hs1] at hget
                                        cases Option.some.inj hget
                                        refine ⟨by simpa [hfs, hfa, hfm] using heqTy, ?_⟩
                                        intro x hx
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                        rcases hx with rfl | rfl
                                        · exact ⟨ha_lt_s, Or.inr (Or.inr (Or.inl rfl))⟩
                                        · exact ⟨hmid_lt_s, Or.inr (Or.inl rfl)⟩
                                      · rw [hs2] at hget
                                        cases Option.some.inj hget
                                        refine ⟨by simpa [hfm, hfa, hfb] using hmid, ?_⟩
                                        intro x hx
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                        rcases hx with rfl | rfl
                                        · exact ⟨ha_lt_mid, Or.inr (Or.inr (Or.inl rfl))⟩
                                        · exact ⟨hb_lt_mid, Or.inr (Or.inr (Or.inr rfl))⟩
                                      · rw [hs3] at hget; cases hget
                                      · rw [hs4] at hget
                                        cases Option.some.inj hget
                                        exact ⟨by simpa [hfb] using hbool, fun x hx => by simp at hx⟩
                                  obtain ⟨p, hp⟩ := matchType_of_hom hom
                                  rw [hfs] at hp
                                  simp [termLicensed, hreg, hp]

#print axioms matchType_of_hom_spec
#print axioms matchType_of_hom
#print axioms matchType_refl
#print axioms matchType_eqSchema

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness
