module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mettapedia.OSLF.Syntax.NominalAtoms
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Raw nominal terms over a binding signature

The named syntax of a binding signature (`Mettapedia.OSLF.Binding.Signature`), with no alpha
quotient. A term is an occurrence of an atom at a sort, or an operator applied to its arguments.
Following the signature's arity, an argument of declared binders `bs` records the atoms it binds, one
per sort of `bs` (`Names bs`), with the head innermost, as in the native context `bs ++ Γ`. Binder
names are part of the raw term; two binders of one argument may carry the same name, and the inner
one shadows the outer.

* `Raw.rename f` renames every atom, binders and bound positions included. For a permutation `π`
  this is the action `π • t`. **Equivariance** in this file means invariance under such a global
  permutation. Alpha-equivalence, which renames one binder at a time, is a different and finer
  matter (`NominalAlpha`).
* `Raw.occurs t`: every atom occurring in `t`, whether free, as a binder or in bound position. It is
  the support of the raw term (`Raw.supp_eq_occurs`): a raw term is moved by any swapping that moves
  one of its atoms.
* `Raw.free t`: the free atoms. They are contained in the occurring atoms (`Raw.free_subset_occurs`),
  and they are the support of the alpha-class (`NominalAlpha`).

Both are equivariant (`Raw.occurs_smul`, `Raw.free_smul`).

## References

* M. J. Gabbay and A. M. Pitts (2002), *A New Approach to Abstract Syntax with Variable Binding*,
  Formal Aspects of Computing 13, 341–363: raw terms with explicit binder names, acted on by
  permutations.
* A. M. Pitts (2013), *Nominal Sets*, Cambridge University Press, chapter 8: nominal algebraic data
  types over binding signatures.
* C. Urban (2008), *Nominal Techniques in Isabelle/HOL*, Journal of Automated Reasoning 40,
  327–356: raw terms before the alpha quotient, and permutations acting on them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal

/-! ## Names for a list of sorts -/

section Names

variable {σ : Type}

/-- **Names for a list of sorts**: one atom name per entry. `Names bs` names the atoms a binder of
declared sorts `bs` binds, and `Names Γ` names the variables of a context `Γ`; the atom at an entry
has that entry's sort. The head is innermost, as in the native context `bs ++ Γ`. -/
inductive Names : List σ → Type
  | nil : Names []
  | cons {s : σ} {bs : List σ} (n : ℕ) (rest : Names bs) : Names (s :: bs)

namespace Names

/-- The atoms named, in order: entry `i` is the atom of the `i`-th sort with the `i`-th name. -/
def atoms : {bs : List σ} → Names bs → List (Atom σ)
  | _, .nil => []
  | _, .cons (s := s) n rest => ⟨s, n⟩ :: rest.atoms

@[simp] theorem atoms_nil : (Names.nil : Names (σ := σ) []).atoms = [] := rfl

@[simp] theorem atoms_cons {s : σ} {bs : List σ} (n : ℕ) (rest : Names bs) :
    (Names.cons (s := s) n rest).atoms = ⟨s, n⟩ :: rest.atoms := rfl

theorem map_sort_atoms : ∀ {bs : List σ} (xs : Names bs), xs.atoms.map Atom.sort = bs
  | _, .nil => rfl
  | _, .cons _ rest => by simp [map_sort_atoms rest]

theorem length_atoms {bs : List σ} (xs : Names bs) : xs.atoms.length = bs.length := by
  have := congrArg List.length (map_sort_atoms xs)
  rwa [List.length_map] at this

/-- Extending a list of names by the names of a context. -/
def append : {bs Γ : List σ} → Names bs → Names Γ → Names (bs ++ Γ)
  | _, _, .nil, ν => ν
  | _, _, .cons n rest, ν => .cons n (rest.append ν)

@[simp] theorem nil_append {Γ : List σ} (ν : Names Γ) : Names.nil.append ν = ν := rfl

@[simp] theorem cons_append {s : σ} {bs Γ : List σ} (n : ℕ) (rest : Names bs) (ν : Names Γ) :
    (Names.cons (s := s) n rest).append ν = .cons n (rest.append ν) := rfl

@[simp] theorem atoms_append : ∀ {bs Γ : List σ} (xs : Names bs) (ν : Names Γ),
    (xs.append ν).atoms = xs.atoms ++ ν.atoms
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, ν => by simp [atoms_append rest ν]

/-- Renaming every name by a family of maps, one per sort. -/
def rename (f : σ → ℕ → ℕ) : {bs : List σ} → Names bs → Names bs
  | _, .nil => .nil
  | _, .cons (s := s) n rest => .cons (f s n) (rest.rename f)

@[simp] theorem atoms_rename (f : σ → ℕ → ℕ) : ∀ {bs : List σ} (xs : Names bs),
    (xs.rename f).atoms = xs.atoms.map (Atom.rename f)
  | _, .nil => rfl
  | _, .cons _ rest => by simp [rename, atoms_rename f rest]

theorem rename_id : ∀ {bs : List σ} (xs : Names bs), xs.rename (fun _ n => n) = xs
  | _, .nil => rfl
  | _, .cons _ rest => by simp [rename, rename_id rest]

theorem rename_rename (f g : σ → ℕ → ℕ) : ∀ {bs : List σ} (xs : Names bs),
    (xs.rename f).rename g = xs.rename (fun s n => g s (f s n))
  | _, .nil => rfl
  | _, .cons _ rest => by simp [rename, rename_rename f g rest]

theorem rename_append (f : σ → ℕ → ℕ) : ∀ {bs Γ : List σ} (xs : Names bs) (ν : Names Γ),
    (xs.append ν).rename f = (xs.rename f).append (ν.rename f)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, ν => by simp [rename, rename_append f rest ν]

theorem rename_congr {f g : σ → ℕ → ℕ} : ∀ {bs : List σ} (xs : Names bs),
    (∀ a ∈ xs.atoms, a.rename f = a.rename g) → xs.rename f = xs.rename g
  | _, .nil, _ => rfl
  | _, .cons (s := s) n rest, h => by
      have hn := congrArg Atom.name (h ⟨s, n⟩ (by simp))
      simp only [Atom.rename_mk] at hn
      simp only [rename, hn, rename_congr rest fun a ha => h a (by simp [ha])]

instance {bs : List σ} : MulAction (Perm σ) (Names bs) where
  smul π xs := xs.rename (fun s => π s)
  one_smul xs := rename_id xs
  mul_smul π π' xs := (rename_rename (fun s => π' s) (fun s => π s) xs).symm

theorem smul_def (π : Perm σ) {bs : List σ} (xs : Names bs) : π • xs = xs.rename (fun s => π s) :=
  rfl

@[simp] theorem smul_cons (π : Perm σ) {s : σ} {bs : List σ} (n : ℕ) (rest : Names bs) :
    π • Names.cons (s := s) n rest = .cons (π s n) (π • rest) := rfl

@[simp] theorem smul_nil (π : Perm σ) : π • (Names.nil : Names (σ := σ) []) = .nil := rfl

@[simp] theorem atoms_smul (π : Perm σ) {bs : List σ} (xs : Names bs) :
    (π • xs).atoms = xs.atoms.map (π • ·) :=
  atoms_rename _ xs

theorem smul_append (π : Perm σ) {bs Γ : List σ} (xs : Names bs) (ν : Names Γ) :
    π • xs.append ν = (π • xs).append (π • ν) :=
  rename_append _ xs ν

/-- The name at a position. -/
def nameAt : {Γ : List σ} → Names Γ → {s : σ} → Var Γ s → ℕ
  | _, .cons n _, _, .zero => n
  | _, .cons _ rest, _, .succ v => rest.nameAt v

/-- The atom at a position: the position's sort, with the name there. -/
def atomAt {Γ : List σ} (ν : Names Γ) {s : σ} (v : Var Γ s) : Atom σ := ⟨s, ν.nameAt v⟩

@[simp] theorem sort_atomAt {Γ : List σ} (ν : Names Γ) {s : σ} (v : Var Γ s) :
    (ν.atomAt v).sort = s := rfl

theorem atomAt_mem_atoms : ∀ {Γ : List σ} (ν : Names Γ) {s : σ} (v : Var Γ s),
    ν.atomAt v ∈ ν.atoms
  | _, .cons _ _, _, .zero => List.mem_cons_self
  | _, .cons _ rest, _, .succ v => List.mem_cons_of_mem _ (atomAt_mem_atoms rest v)

@[simp] theorem atomAt_smul (π : Perm σ) : ∀ {Γ : List σ} (ν : Names Γ) {s : σ} (v : Var Γ s),
    (π • ν).atomAt v = π • ν.atomAt v
  | _, .cons _ _, _, .zero => rfl
  | _, .cons _ rest, _, .succ v => atomAt_smul π rest v

/-- The names `k, k + 1, …`, one per sort: distinct, and above any name below `k`. -/
def above : (bs : List σ) → ℕ → Names bs
  | [], _ => .nil
  | _ :: bs, k => .cons k (above bs (k + 1))

theorem name_mem_atoms_above : ∀ (bs : List σ) (k : ℕ) {a : Atom σ}, a ∈ (above bs k).atoms →
    k ≤ a.name ∧ a.name < k + bs.length
  | [], _, _, h => by
      rw [above, atoms_nil] at h
      nomatch h
  | _ :: bs, k, a, h => by
      simp only [above, atoms_cons, List.mem_cons] at h
      rw [List.length_cons]
      rcases h with rfl | h
      · exact ⟨le_rfl, by dsimp only; omega⟩
      · have := name_mem_atoms_above bs (k + 1) h
        omega

theorem nodup_atoms_above : ∀ (bs : List σ) (k : ℕ), (above bs k).atoms.Nodup
  | [], _ => List.nodup_nil
  | _ :: bs, k => by
      simp only [above, atoms_cons, List.nodup_cons]
      refine ⟨fun h => ?_, nodup_atoms_above bs (k + 1)⟩
      have := (name_mem_atoms_above bs (k + 1) h).1
      simp only at this
      omega

/-- **Fresh names extend a nodup context to a nodup context**: names from `k` on, prepended to a
context whose names lie below `k`. -/
theorem nodup_above_append {bs Γ : List σ} {k : ℕ} {ν : Names Γ} (hν : ν.atoms.Nodup)
    (hk : ∀ a ∈ ν.atoms, a.name < k) : ((above bs k).append ν).atoms.Nodup := by
  rw [atoms_append, List.nodup_append]
  refine ⟨nodup_atoms_above bs k, hν, fun a ha b hb e => ?_⟩
  subst e
  exact absurd (hk a hb) (Nat.not_lt.mpr (name_mem_atoms_above bs k ha).1)

theorem name_lt_of_mem_above_append {bs Γ : List σ} {k : ℕ} {ν : Names Γ}
    (hk : ∀ a ∈ ν.atoms, a.name < k) :
    ∀ a ∈ ((above bs k).append ν).atoms, a.name < k + bs.length := by
  intro a ha
  rw [atoms_append, List.mem_append] at ha
  rcases ha with ha | ha
  · exact (name_mem_atoms_above bs k ha).2
  · exact Nat.lt_of_lt_of_le (hk a ha) (Nat.le_add_right _ _)

/-- The names of a list of atoms, as names for the list of their sorts. -/
def ofList : (L : List (Atom σ)) → Names (L.map Atom.sort)
  | [] => .nil
  | a :: L => .cons a.name (ofList L)

@[simp] theorem atoms_ofList : ∀ (L : List (Atom σ)), (ofList L).atoms = L
  | [] => rfl
  | _ :: L => by simp [ofList, atoms_ofList L]

/-! ### Looking a name up -/

variable [DecidableEq σ]

/-- **Lookup**: the first position carrying the atom `a`, if any. Inner entries shadow outer ones. -/
def find : {Γ : List σ} → Names Γ → (a : Atom σ) → Option (Var Γ a.sort)
  | _, .nil, _ => none
  | _, .cons (s := t) m rest, a =>
      if h : t = a.sort ∧ m = a.name then some (h.1 ▸ Var.zero) else (rest.find a).map Var.succ

@[simp] theorem find_nil (a : Atom σ) : (Names.nil : Names (σ := σ) []).find a = none := rfl

@[simp] theorem find_cons_self {s : σ} {bs : List σ} (n : ℕ) (rest : Names bs) :
    (Names.cons (s := s) n rest).find ⟨s, n⟩ = some .zero := by
  simp [find]

theorem find_cons_of_ne {t : σ} {bs : List σ} {m : ℕ} (rest : Names bs) {a : Atom σ}
    (h : a ≠ ⟨t, m⟩) : (Names.cons (s := t) m rest).find a = (rest.find a).map Var.succ := by
  have : ¬ (t = a.sort ∧ m = a.name) := by
    rintro ⟨rfl, rfl⟩
    exact h rfl
  simp [find, this]

/-- A name is found exactly when its atom is named. -/
theorem find_isSome_iff : ∀ {Γ : List σ} (ν : Names Γ) (a : Atom σ),
    (ν.find a).isSome ↔ a ∈ ν.atoms
  | _, .nil, _ => by simp
  | _, .cons (s := t) m rest, a => by
      by_cases h : a = ⟨t, m⟩
      · subst h
        simp
      · rw [find_cons_of_ne rest h, Option.isSome_map, find_isSome_iff rest a]
        simp [h]

theorem find_eq_none_iff {Γ : List σ} (ν : Names Γ) (a : Atom σ) :
    ν.find a = none ↔ a ∉ ν.atoms := by
  rw [← find_isSome_iff, Option.not_isSome_iff_eq_none]

/-- **Lookup is sound**: the position found carries the atom looked up. -/
theorem atomAt_of_find : ∀ {Γ : List σ} (ν : Names Γ) {a : Atom σ} {v : Var Γ a.sort},
    ν.find a = some v → ν.atomAt v = a
  | _, .nil, _, _, h => by simp at h
  | _, .cons (s := t) m rest, a, v, h => by
      by_cases ha : a = ⟨t, m⟩
      · subst ha
        rw [find_cons_self] at h
        cases h
        rfl
      · rw [find_cons_of_ne rest ha] at h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        exact atomAt_of_find rest hw

/-- Two atoms found at one position are equal. -/
theorem eq_of_find_eq {Γ : List σ} (ν : Names Γ) {s : σ} {m n : ℕ} {v : Var Γ s}
    (hm : ν.find ⟨s, m⟩ = some v) (hn : ν.find ⟨s, n⟩ = some v) : m = n := by
  have em := atomAt_of_find ν hm
  have en := atomAt_of_find ν hn
  have := em.symm.trans en
  simpa using this

/-- **Lookup is complete on nodup contexts**: every position is found from its own atom. -/
theorem find_atomAt : ∀ {Γ : List σ} (ν : Names Γ), ν.atoms.Nodup → ∀ {s : σ} (v : Var Γ s),
    ν.find (ν.atomAt v) = some v
  | _, .cons (s := t) m rest, _, _, .zero => find_cons_self m rest
  | _, .cons (s := t) m rest, h, _, .succ v => by
      rw [atoms_cons, List.nodup_cons] at h
      have hne : rest.atomAt v ≠ ⟨t, m⟩ := fun e => h.1 (e ▸ atomAt_mem_atoms rest v)
      change (Names.cons m rest).find (rest.atomAt v) = some (Var.succ v)
      rw [find_cons_of_ne rest hne, find_atomAt rest h.2 v]
      rfl

/-- **Lookup is equivariant**: a permuted context finds the permuted atom at the same position. -/
theorem find_smul (π : Perm σ) : ∀ {Γ : List σ} (ν : Names Γ) (s : σ) (n : ℕ),
    (π • ν).find ⟨s, π s n⟩ = ν.find ⟨s, n⟩
  | _, .nil, _, _ => rfl
  | _, .cons (s := t) m rest, s, n => by
      by_cases h : (⟨s, n⟩ : Atom σ) = ⟨t, m⟩
      · cases h
        simp
      · have h' : (⟨s, π s n⟩ : Atom σ) ≠ ⟨t, π t m⟩ := by
          intro e
          rw [Atom.mk.injEq] at e
          obtain ⟨rfl, e⟩ := e
          exact h (by rw [(π s).injective e])
        rw [smul_cons, find_cons_of_ne _ h', find_cons_of_ne _ h, find_smul π rest s n]

/-- The swapping product exchanging each name of `xs` with the name of `cs` at the same entry, the
innermost first: it sends the atom first named at an entry of `xs` to the atom of `cs` there. -/
def swaps : {bs : List σ} → Names bs → Names bs → Perm σ
  | _, .nil, .nil => 1
  | _, .cons (s := b) x xs, .cons c cs => swaps xs cs * Perm.swap b x c

/-- Atoms named by neither list are fixed. -/
theorem swaps_smul_of_notMem : ∀ {bs : List σ} (xs cs : Names bs) {a : Atom σ},
    a ∉ xs.atoms → a ∉ cs.atoms → swaps xs cs • a = a
  | _, .nil, .nil, _, _, _ => one_smul _ _
  | _, .cons (s := b) x xs, .cons c cs, a, hx, hc => by
      simp only [atoms_cons, List.mem_cons, not_or] at hx hc
      rw [swaps, mul_smul, Perm.swap_smul_of_ne hx.1 hc.1, swaps_smul_of_notMem xs cs hx.2 hc.2]

/-- **Concretion**: with distinct fresh names `cs`, the atom first named at an entry of `xs` goes
to the atom of `cs` at that entry. -/
theorem swaps_smul_of_find : ∀ {bs : List σ} (xs cs : Names bs), cs.atoms.Nodup →
    (∀ c ∈ cs.atoms, c ∉ xs.atoms) → ∀ {a : Atom σ} {v : Var bs a.sort},
    xs.find a = some v → swaps xs cs • a = cs.atomAt v
  | _, .nil, .nil, _, _, _, _, h => by simp at h
  | _, .cons (s := b) x xs, .cons c cs, hnd, hfr, a, v, h => by
      rw [atoms_cons, List.nodup_cons] at hnd
      have hcx : (⟨b, c⟩ : Atom σ) ∉ xs.atoms := fun e =>
        hfr ⟨b, c⟩ (by simp) (by simp [e])
      have hcc : (⟨b, c⟩ : Atom σ) ∉ cs.atoms := hnd.1
      have hfr' : ∀ c' ∈ cs.atoms, c' ∉ xs.atoms := fun c' hc' e =>
        hfr c' (by simp [hc']) (by simp [e])
      by_cases ha : a = ⟨b, x⟩
      · subst ha
        rw [find_cons_self] at h
        cases h
        rw [swaps, mul_smul, Perm.swap_smul_left, swaps_smul_of_notMem xs cs hcx hcc]
        rfl
      · rw [find_cons_of_ne xs ha] at h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        have hac : a ≠ ⟨b, c⟩ := by
          rintro rfl
          exact hfr ⟨b, c⟩ (by simp) (by
            rw [atoms_cons, List.mem_cons]
            exact Or.inr ((find_isSome_iff xs _).mp (by rw [hw]; rfl)))
        rw [swaps, mul_smul, Perm.swap_smul_of_ne ha hac, swaps_smul_of_find xs cs hnd.2 hfr' hw]
        rfl

theorem swaps_smul_names : ∀ {bs : List σ} (xs cs : Names bs), xs.atoms.Nodup → cs.atoms.Nodup →
    (∀ c ∈ cs.atoms, c ∉ xs.atoms) → swaps xs cs • xs = cs
  | _, .nil, .nil, _, _, _ => rfl
  | _, .cons (s := b) x xs, .cons c cs, hx, hc, hfr => by
      have hfind : (Names.cons (s := b) x xs).find ⟨b, x⟩ = some .zero := find_cons_self x xs
      have h0 := swaps_smul_of_find (.cons x xs) (.cons c cs) hc hfr hfind
      rw [atoms_cons, List.nodup_cons] at hx hc
      have hfr' : ∀ c' ∈ cs.atoms, c' ∉ xs.atoms := fun c' hc' e =>
        hfr c' (by simp [hc']) (by simp [e])
      have hxc : (⟨b, c⟩ : Atom σ) ∉ xs.atoms := fun e => hfr ⟨b, c⟩ (by simp) (by simp [e])
      have hrest : swaps (.cons (s := b) x xs) (.cons c cs) • xs = cs := by
        rw [swaps, mul_smul]
        have : Perm.swap b x c • xs = xs := by
          rw [smul_def]
          conv_rhs => rw [← rename_id xs]
          refine rename_congr xs fun a ha => ?_
          have hax : a ≠ ⟨b, x⟩ := fun e => hx.1 (e ▸ ha)
          have hac : a ≠ ⟨b, c⟩ := fun e => hxc (e ▸ ha)
          exact Perm.swap_smul_of_ne hax hac
        rw [this, swaps_smul_names xs cs hx.2 hc.2 hfr']
      rw [smul_cons, hrest]
      exact congrArg (fun n => Names.cons n cs) (congrArg Atom.name h0)

end Names

end Names

/-- The finite set of a mapped list is the image of the finite set of the list. -/
private theorem toFinset_map_eq_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext b
  simp

/-! ## Raw terms -/

variable {S : Signature}

mutual
/-- **Raw nominal terms**: an occurrence of the atom `⟨s, n⟩` at its sort `s`, or an operator applied
to its arguments. There is no alpha quotient: binders keep their names. -/
inductive Raw (S : Signature) : S.Srt → Type where
  | atom {s : S.Srt} (n : ℕ) : Raw S s
  | op {s : S.Srt} (o : S.Op s) (args : RawArgs S (S.arity o)) : Raw S s

/-- The arguments of an operator. An argument of declared binders `bs` records the atoms it binds,
one per sort of `bs`, the head innermost. -/
inductive RawArgs (S : Signature) : List (List S.Srt × S.Srt) → Type where
  | nil : RawArgs S []
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
      (binders : Names bs) (body : Raw S s) (tail : RawArgs S as) : RawArgs S ((bs, s) :: as)
end

/-! ## Renaming and the permutation action -/

mutual
/-- Renaming every atom by a family of maps on names, one per sort: binders, bound positions and
free positions alike. -/
def Raw.rename (f : S.Srt → ℕ → ℕ) : {s : S.Srt} → Raw S s → Raw S s
  | s, .atom n => .atom (f s n)
  | _, .op o args => .op o (RawArgs.rename f args)

def RawArgs.rename (f : S.Srt → ℕ → ℕ) :
    {as : List (List S.Srt × S.Srt)} → RawArgs S as → RawArgs S as
  | _, .nil => .nil
  | _, .cons xs t tl => .cons (xs.rename f) (Raw.rename f t) (RawArgs.rename f tl)
end

mutual
theorem Raw.rename_id : ∀ {s : S.Srt} (t : Raw S s), t.rename (fun _ n => n) = t
  | _, .atom _ => rfl
  | _, .op _ args => by rw [Raw.rename, RawArgs.rename_id args]

theorem RawArgs.rename_id : ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    args.rename (fun _ n => n) = args
  | _, .nil => rfl
  | _, .cons xs t tl => by
      rw [RawArgs.rename, Names.rename_id, Raw.rename_id t, RawArgs.rename_id tl]
end

mutual
theorem Raw.rename_rename (f g : S.Srt → ℕ → ℕ) : ∀ {s : S.Srt} (t : Raw S s),
    (t.rename f).rename g = t.rename (fun s n => g s (f s n))
  | _, .atom _ => rfl
  | _, .op _ args => by rw [Raw.rename, Raw.rename, Raw.rename, RawArgs.rename_rename f g args]

theorem RawArgs.rename_rename (f g : S.Srt → ℕ → ℕ) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (args.rename f).rename g = args.rename (fun s n => g s (f s n))
  | _, .nil => rfl
  | _, .cons xs t tl => by
      rw [RawArgs.rename, RawArgs.rename, RawArgs.rename, Names.rename_rename,
        Raw.rename_rename f g t, RawArgs.rename_rename f g tl]
end

instance {s : S.Srt} : MulAction (Perm S.Srt) (Raw S s) where
  smul π t := t.rename (fun s => π s)
  one_smul t := Raw.rename_id t
  mul_smul π π' t := (Raw.rename_rename (fun s => π' s) (fun s => π s) t).symm

instance {as : List (List S.Srt × S.Srt)} : MulAction (Perm S.Srt) (RawArgs S as) where
  smul π args := args.rename (fun s => π s)
  one_smul args := RawArgs.rename_id args
  mul_smul π π' args := (RawArgs.rename_rename (fun s => π' s) (fun s => π s) args).symm

namespace Raw

theorem smul_def (π : Perm S.Srt) {s : S.Srt} (t : Raw S s) : π • t = t.rename (fun s => π s) := rfl

@[simp] theorem smul_atom (π : Perm S.Srt) {s : S.Srt} (n : ℕ) :
    π • (Raw.atom n : Raw S s) = .atom (π s n) := rfl

@[simp] theorem smul_op (π : Perm S.Srt) {s : S.Srt} (o : S.Op s) (args : RawArgs S (S.arity o)) :
    π • Raw.op o args = .op o (π • args) := rfl

end Raw

namespace RawArgs

theorem smul_def (π : Perm S.Srt) {as : List (List S.Srt × S.Srt)} (args : RawArgs S as) :
    π • args = args.rename (fun s => π s) := rfl

@[simp] theorem smul_nil (π : Perm S.Srt) : π • (RawArgs.nil : RawArgs S []) = .nil := rfl

@[simp] theorem smul_cons (π : Perm S.Srt) {bs : List S.Srt} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} (xs : Names bs) (t : Raw S s) (tl : RawArgs S as) :
    π • RawArgs.cons xs t tl = .cons (π • xs) (π • t) (π • tl) := rfl

end RawArgs

/-! ## Occurring atoms and free atoms -/

variable [DecidableEq S.Srt]

mutual
/-- **Every atom occurring** in a raw term: free, as a binder, or in bound position. -/
def Raw.occurs : {s : S.Srt} → Raw S s → Finset (Atom S.Srt)
  | s, .atom n => {⟨s, n⟩}
  | _, .op _ args => RawArgs.occurs args

def RawArgs.occurs : {as : List (List S.Srt × S.Srt)} → RawArgs S as → Finset (Atom S.Srt)
  | _, .nil => ∅
  | _, .cons xs t tl => xs.atoms.toFinset ∪ Raw.occurs t ∪ RawArgs.occurs tl
end

mutual
/-- **The free atoms** of a raw term: the occurrences outside the scope of a binder of the same
atom. -/
def Raw.free : {s : S.Srt} → Raw S s → Finset (Atom S.Srt)
  | s, .atom n => {⟨s, n⟩}
  | _, .op _ args => RawArgs.free args

def RawArgs.free : {as : List (List S.Srt × S.Srt)} → RawArgs S as → Finset (Atom S.Srt)
  | _, .nil => ∅
  | _, .cons xs t tl => (Raw.free t \ xs.atoms.toFinset) ∪ RawArgs.free tl
end

@[simp] theorem Raw.occurs_atom {s : S.Srt} (n : ℕ) : (Raw.atom n : Raw S s).occurs = {⟨s, n⟩} :=
  rfl

@[simp] theorem Raw.occurs_op {s : S.Srt} (o : S.Op s) (args : RawArgs S (S.arity o)) :
    (Raw.op o args).occurs = args.occurs := rfl

@[simp] theorem RawArgs.occurs_nil : (RawArgs.nil : RawArgs S []).occurs = ∅ := rfl

@[simp] theorem RawArgs.occurs_cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
    (xs : Names bs) (t : Raw S s) (tl : RawArgs S as) :
    (RawArgs.cons xs t tl).occurs = xs.atoms.toFinset ∪ t.occurs ∪ tl.occurs := rfl

@[simp] theorem Raw.free_atom {s : S.Srt} (n : ℕ) : (Raw.atom n : Raw S s).free = {⟨s, n⟩} := rfl

@[simp] theorem Raw.free_op {s : S.Srt} (o : S.Op s) (args : RawArgs S (S.arity o)) :
    (Raw.op o args).free = args.free := rfl

@[simp] theorem RawArgs.free_nil : (RawArgs.nil : RawArgs S []).free = ∅ := rfl

@[simp] theorem RawArgs.free_cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
    (xs : Names bs) (t : Raw S s) (tl : RawArgs S as) :
    (RawArgs.cons xs t tl).free = (t.free \ xs.atoms.toFinset) ∪ tl.free := rfl

mutual
/-- **Free atoms occur**: an atom free in a raw term occurs in it. The converse fails: a bound atom
occurs and need not be free (`NominalControls`). -/
theorem Raw.free_subset_occurs : ∀ {s : S.Srt} (t : Raw S s), t.free ⊆ t.occurs
  | _, .atom _ => subset_rfl
  | _, .op _ args => RawArgs.free_subset_occurs args

theorem RawArgs.free_subset_occurs : ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    args.free ⊆ args.occurs
  | _, .nil => subset_rfl
  | _, .cons xs t tl => by
      rw [RawArgs.free_cons, RawArgs.occurs_cons]
      exact Finset.union_subset
        ((Finset.sdiff_subset.trans (Raw.free_subset_occurs t)).trans
          (Finset.subset_union_right.trans Finset.subset_union_left))
        ((RawArgs.free_subset_occurs tl).trans Finset.subset_union_right)
end

/-! ## Equivariance of occurrences and free atoms -/

mutual
theorem Raw.occurs_rename (f : S.Srt → ℕ → ℕ) : ∀ {s : S.Srt} (t : Raw S s),
    (t.rename f).occurs = t.occurs.image (Atom.rename f)
  | _, .atom _ => by simp [Raw.rename]
  | _, .op _ args => by rw [Raw.rename, Raw.occurs_op, Raw.occurs_op, RawArgs.occurs_rename f args]

theorem RawArgs.occurs_rename (f : S.Srt → ℕ → ℕ) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (args.rename f).occurs = args.occurs.image (Atom.rename f)
  | _, .nil => rfl
  | _, .cons xs t tl => by
      rw [RawArgs.rename, RawArgs.occurs_cons, RawArgs.occurs_cons, Raw.occurs_rename f t,
        RawArgs.occurs_rename f tl, Names.atoms_rename, toFinset_map_eq_image,
        Finset.image_union, Finset.image_union]
end

theorem Raw.occurs_smul (π : Perm S.Srt) {s : S.Srt} (t : Raw S s) :
    (π • t).occurs = t.occurs.image (π • ·) :=
  Raw.occurs_rename _ t

theorem RawArgs.occurs_smul (π : Perm S.Srt) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) : (π • args).occurs = args.occurs.image (π • ·) :=
  RawArgs.occurs_rename _ args

mutual
/-- **Free atoms are equivariant**: a global permutation permutes the free atoms. -/
theorem Raw.free_smul (π : Perm S.Srt) : ∀ {s : S.Srt} (t : Raw S s),
    (π • t).free = t.free.image (π • ·)
  | _, .atom _ => by simp
  | _, .op _ args => by rw [Raw.smul_op, Raw.free_op, Raw.free_op, RawArgs.free_smul π args]

theorem RawArgs.free_smul (π : Perm S.Srt) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (π • args).free = args.free.image (π • ·)
  | _, .nil => rfl
  | _, .cons xs t tl => by
      rw [RawArgs.smul_cons, RawArgs.free_cons, RawArgs.free_cons, Raw.free_smul π t,
        RawArgs.free_smul π tl, Names.atoms_smul, toFinset_map_eq_image, Finset.image_union,
        Finset.image_sdiff _ _ (MulAction.injective π)]
end

mutual
/-- Renamings agreeing on the occurring atoms rename alike. -/
theorem Raw.rename_congr {f g : S.Srt → ℕ → ℕ} : ∀ {s : S.Srt} (t : Raw S s),
    (∀ a ∈ t.occurs, a.rename f = a.rename g) → t.rename f = t.rename g
  | s, .atom n, h => by
      have := congrArg Atom.name (h ⟨s, n⟩ (by simp))
      simp only [Atom.rename_mk] at this
      simp [Raw.rename, this]
  | _, .op _ args, h => by
      rw [Raw.rename, Raw.rename, RawArgs.rename_congr args h]

theorem RawArgs.rename_congr {f g : S.Srt → ℕ → ℕ} :
    ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (∀ a ∈ args.occurs, a.rename f = a.rename g) → args.rename f = args.rename g
  | _, .nil, _ => rfl
  | _, .cons xs t tl, h => by
      rw [RawArgs.occurs_cons] at h
      rw [RawArgs.rename, RawArgs.rename,
        Names.rename_congr xs fun a ha => h a (by simp [ha]),
        Raw.rename_congr t fun a ha => h a (by simp [ha]),
        RawArgs.rename_congr tl fun a ha => h a (by simp [ha])]
end

/-- Permutations agreeing on the occurring atoms act alike. -/
theorem Raw.smul_congr {π π' : Perm S.Srt} {s : S.Srt} (t : Raw S s)
    (h : ∀ a ∈ t.occurs, π • a = π' • a) : π • t = π' • t :=
  Raw.rename_congr t h

theorem RawArgs.smul_congr {π π' : Perm S.Srt} {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) (h : ∀ a ∈ args.occurs, π • a = π' • a) : π • args = π' • args :=
  RawArgs.rename_congr args h

/-- A permutation fixing every occurring atom fixes the raw term. -/
theorem Raw.smul_eq_self {π : Perm S.Srt} {s : S.Srt} (t : Raw S s)
    (h : ∀ a ∈ t.occurs, π • a = a) : π • t = t := by
  rw [Raw.smul_congr (π' := 1) t (fun a ha => (h a ha).trans (one_smul _ a).symm), one_smul]

theorem RawArgs.smul_eq_self {π : Perm S.Srt} {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) (h : ∀ a ∈ args.occurs, π • a = a) : π • args = args := by
  rw [RawArgs.smul_congr (π' := 1) args (fun a ha => (h a ha).trans (one_smul _ a).symm),
    one_smul]

/-- Swapping two atoms that do not occur leaves a raw term unchanged. -/
theorem Raw.swap_smul_eq_self {s : S.Srt} (t : Raw S s) {b : S.Srt} {m n : ℕ}
    (hm : (⟨b, m⟩ : Atom S.Srt) ∉ t.occurs) (hn : (⟨b, n⟩ : Atom S.Srt) ∉ t.occurs) :
    Perm.swap b m n • t = t :=
  t.smul_eq_self fun _ ha =>
    Perm.swap_smul_of_ne (fun e => hm (e ▸ ha)) (fun e => hn (e ▸ ha))

theorem RawArgs.swap_smul_eq_self {as : List (List S.Srt × S.Srt)} (args : RawArgs S as)
    {b : S.Srt} {m n : ℕ} (hm : (⟨b, m⟩ : Atom S.Srt) ∉ args.occurs)
    (hn : (⟨b, n⟩ : Atom S.Srt) ∉ args.occurs) : Perm.swap b m n • args = args :=
  args.smul_eq_self fun _ ha =>
    Perm.swap_smul_of_ne (fun e => hm (e ▸ ha)) (fun e => hn (e ▸ ha))

/-! ## Raw terms as a nominal set -/

/-- The occurring atoms support a raw term. -/
theorem Raw.supports_occurs {s : S.Srt} (t : Raw S s) :
    Supports (↑t.occurs : Set (Atom S.Srt)) t :=
  fun _ _ _ hm hn => t.swap_smul_eq_self hm hn

/-- **The support of a raw term is the set of all atoms occurring in it**, bound ones included: a
swapping that moves an occurring atom moves the raw term. The support of the alpha-class is smaller,
the free atoms (`NominalAlpha`). -/
theorem Raw.supp_eq_occurs {s : S.Srt} (t : Raw S s) :
    supp (σ := S.Srt) t = ↑t.occurs := by
  apply Set.Subset.antisymm (supp_subset t.supports_occurs)
  intro a ha A hA
  by_contra haA
  obtain ⟨b, m⟩ := a
  let k := Atom.freshName (A ∪ t.occurs)
  have hk : (⟨b, k⟩ : Atom S.Srt) ∉ A ∪ t.occurs := Atom.notMem_of_freshName_le le_rfl
  rw [Finset.mem_union, not_or] at hk
  have hfix := hA b m k haA hk.1
  have hocc := congrArg Raw.occurs hfix
  rw [Raw.occurs_smul] at hocc
  have : (⟨b, m⟩ : Atom S.Srt) ∈ t.occurs.image (Perm.swap b m k • ·) := by
    rw [hocc]
    exact ha
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp this
  have : c = ⟨b, k⟩ := by
    have := congrArg (Perm.swap b m k • ·) hce
    simpa [Perm.swap_apply_same, Equiv.swap_apply_left] using this
  exact hk.2 (this ▸ hc)

theorem Raw.finitelySupported {s : S.Srt} (t : Raw S s) : FinitelySupported (σ := S.Srt) t :=
  ⟨t.occurs, t.supports_occurs⟩

/-- **Freshness for a raw term is not occurring in it**, bound occurrences included. Freshness for
its alpha-class is not being free (`Alpha.fresh_mk_iff`). -/
theorem Raw.fresh_iff {s : S.Srt} (t : Raw S s) (a : Atom S.Srt) : a # t ↔ a ∉ t.occurs := by
  rw [Fresh, Raw.supp_eq_occurs, Finset.mem_coe]

end Mettapedia.OSLF.Binding.Nominal
