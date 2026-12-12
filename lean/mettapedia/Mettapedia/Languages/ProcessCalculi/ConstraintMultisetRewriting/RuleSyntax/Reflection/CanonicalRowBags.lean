module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Canonical

/-! # A canonical key for a finite bag with shared unknowns
Enumerate row orders and normalize the names *once per entire word*. Take the
finite set of resulting words, or its minimum in a fixed structural order.
This is a finite reference algorithm, not a recommendation to enumerate
permutations in production. It compares first-order row bags, not additional
constraint stores, control state, binder scope, or externally observable names.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.CanonicalRowBags
open Expr Renaming Canonical

def move (π : Equiv.Perm Nat) (rows : List Expr) := rows.map (subst (renamer π))

theorem move_trans (p q : Equiv.Perm Nat) (rows : List Expr) :
    move q (move p rows) = move (p.trans q) rows := by
  simp only [move, List.map_map]
  apply List.map_congr_left
  intro t _
  exact subst_renaming _ _ t

theorem undo (p : Equiv.Perm Nat) (rows : List Expr) : move p.symm (move p rows) = rows := by
  rw [move_trans]
  unfold move
  have point (x : Expr) : subst (renamer (p.trans p.symm)) x = x := by
    change subst (fun i => var (p.symm (p i))) x = x
    simpa only [Equiv.symm_apply_apply] using (subst_var x)
  calc
    _ = rows.map id := List.map_congr_left (fun x _ => point x)
    _ = rows := List.map_id _

def word (rows : List Expr) : Rule Tm := ⟨PUnit.unit, ⟨[],rows,[],[],[]⟩,[]⟩

def contents (r : Rule Tm) : List Expr := r.body.read
def normal (rows : List Expr) : List Expr := contents (canon (word rows))

theorem normal_move (p : Equiv.Perm Nat) (rows : List Expr) :
    normal (move p rows) = normal rows := by
  have eq : word (move p rows) = rename p (word rows) := rfl
  exact congrArg contents ((congrArg canon eq).trans (canon_rename p.injective (word rows)))

theorem normal_is_renaming (rows : List Expr) : ∃ p : Equiv.Perm Nat, move p rows = normal rows := by
  classical
  let rule := word rows
  let names := (occ rule).toFinset
  let f : Nat ↪ Nat := ⟨canonNum rule, canonNum_injective rule⟩
  let e := Finset.equivMap f names
  refine ⟨e.extendSubtype, ?_⟩
  have eq : rename e.extendSubtype rule = rename (canonNum rule) rule := by
    apply rename_congr
    intro v hv
    exact e.extendSubtype_apply_of_mem v (List.mem_toFinset.mpr hv)
  exact congrArg contents eq

def key (rows : List Expr) : Finset (List Expr) := (rows.permutations.map normal).toFinset

theorem mem_key {w xs : List Expr} : w ∈ key xs ↔ ∃ z, z.Perm xs ∧ normal z = w := by
  simp [key, List.mem_permutations]

def Same (xs ys : List Expr) := ∃ p : Equiv.Perm Nat, (move p xs).Perm ys

theorem Same.symm {xs ys} (h : Same xs ys) : Same ys xs := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.symm, ?_⟩
  have inv := hp.symm.map (subst (renamer p.symm))
  change (move p.symm ys).Perm (move p.symm (move p xs)) at inv
  rwa [undo] at inv

theorem key_subset {xs ys} (h : Same xs ys) : key xs ⊆ key ys := by
  obtain ⟨p,hp⟩ := h
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_key.mp hw
  exact mem_key.mpr ⟨move p z,(hz.map _).trans hp,normal_move _ _⟩

theorem key_exact (xs ys : List Expr) : key xs = key ys ↔ Same xs ys := by
  constructor
  · intro eq
    have mem : normal xs ∈ key xs := mem_key.mpr ⟨xs,.refl _,rfl⟩
    obtain ⟨z,hz,same⟩ := mem_key.mp (eq ▸ mem)
    obtain ⟨p,hp⟩ := normal_is_renaming xs
    obtain ⟨q,hq⟩ := normal_is_renaming z
    refine ⟨p.trans q.symm, ?_⟩
    rw [← move_trans, hp, ← same, ← hq, undo]
    exact hz
  · exact fun h => Finset.Subset.antisymm (key_subset h) (key_subset h.symm)

theorem key_nonempty (xs : List Expr) : (key xs).Nonempty :=
  ⟨_,mem_key.mpr ⟨xs,.refl _,rfl⟩⟩

/-- Two intersecting orbit keys coincide. In particular either one's least
word is an exact representative; no hash-injectivity premise is involved. -/
theorem shared_word {xs ys w} (left : w ∈ key xs) (right : w ∈ key ys) : Same xs ys := by
  obtain ⟨a,ha,ea⟩ := mem_key.mp left
  obtain ⟨b,hb,eb⟩ := mem_key.mp right
  obtain ⟨p,hp⟩ := normal_is_renaming a
  obtain ⟨q,hq⟩ := normal_is_renaming b
  refine ⟨p.trans q.symm, (ha.symm.map _).trans ?_⟩
  change (move (p.trans q.symm) a).Perm ys
  rw [← move_trans, hp, ea, ← eb, ← hq, undo]
  exact hb

theorem minimum_exact (order : LinearOrder (List Expr)) (xs ys : List Expr) :
    letI := order
    (key xs).min' (key_nonempty xs) = (key ys).min' (key_nonempty ys) ↔ Same xs ys := by
  let _ := order
  constructor
  · intro e
    exact shared_word ((key xs).min'_mem _) (e ▸ (key ys).min'_mem _)
  · intro h
    simp only [(key_exact _ _).mpr h]

theorem sharing_control :
    key [.var 7,.var 7] = key [.var 42,.var 42] ∧
    key [.var 7,.var 7] ≠ key [.var 42,.var 43] ∧
    key [.sym 0,.var 1] = key [.var 3,.sym 0] ∧
    key [.sym 0,.sym 0] ≠ key [.sym 0] := by
  simp only [key_exact, ne_eq]
  refine ⟨⟨Equiv.swap 7 42, by simp [move, renamer, subst]⟩, ?_,
    ⟨Equiv.swap 1 3, ?_⟩, ?_⟩
  · rintro ⟨p,h⟩
    have a := h.mem_iff.mpr (List.mem_cons_self (a := Expr.var 42))
    have b := h.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_singleton_self (Expr.var 43)))
    simp [move, renamer, subst] at a b
    omega
  · simpa [move, renamer, subst] using List.Perm.swap (Expr.var 3) (.sym 0) []
  · rintro ⟨p,h⟩
    have := h.length_eq
    simp [move] at this

#print axioms key_exact
#print axioms minimum_exact
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.CanonicalRowBags
