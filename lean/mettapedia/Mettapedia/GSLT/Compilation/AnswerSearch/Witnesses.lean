module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Each derivation is counted once

The tree below is proof data. It records the site of each choice and
the intermediate reply of each dependent call. No permutations of
scheduling, names of local variables or witnesses for side conditions
enter its identity. The relation is independent of search and refers
neither to a completed run nor to a bound on the height of the tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v}

inductive Tree (V : Type v) where
  | leaf
  | left (p : Tree V)
  | right (p : Tree V)
  | via (reply : V) (child next : Tree V)
  deriving Repr

/-- The fragment for which no aggregate observations are needed. -/
inductive Positive : Clause Q V → Prop where
  | fail : Positive .fail
  | give {x} : Positive (.give x)
  | alt {a b} : Positive a → Positive b → Positive (.alt a b)
  | use {q k} : (∀ x, Positive (k x)) → Positive (.use q k)

/-- A proof tree relative to the observations of aggregate premises.
A collection or an absence test contributes one continuation, however
many ways the observed bag itself may have been produced. Only a
positive call branches once for every derivation of its reply. -/
inductive DerivesUsing (D : Definition Q V) (obs : Replies Q V) : Clause Q V → V → Tree V → Prop where
  | give {x} : DerivesUsing D obs (.give x) x .leaf
  | left {a b v t} : DerivesUsing D obs a v t → DerivesUsing D obs (.alt a b) v (.left t)
  | right {a b v t} : DerivesUsing D obs b v t → DerivesUsing D obs (.alt a b) v (.right t)
  | via {q k x v child next} : DerivesUsing D obs (D q) x child → DerivesUsing D obs (k x) v next →
      DerivesUsing D obs (.use q k) v (.via x child next)
  | absent {q k v t} : obs q (.done []) → DerivesUsing D obs k v t →
      DerivesUsing D obs (.absent q k) v t
  | one {q k x v t} : Search.once (obs q) (.done [x]) → DerivesUsing D obs (k x) v t →
      DerivesUsing D obs (.one q k) v t
  | collect {q k b v t} : Search.ends (obs q) b → DerivesUsing D obs (k b) v t →
      DerivesUsing D obs (.collect q k) v t

/-- Positive derivations are defined without any observation oracle. -/
abbrev Derives (D : Definition Q V) := DerivesUsing D (fun _ _ => False)

/-- The witnesses have no repetitions. Forgetting them can produce
many equal entries in the result list. -/
def Lists {E : Type w} (R : V → E → Prop) (xs : List V) : Prop :=
  ∃ ts : List (V × E), ts.Nodup ∧ ts.map Prod.fst = xs ∧
    ∀ x t, (x,t) ∈ ts ↔ R x t

namespace Lists

variable {E : Type w} {R S U : V → E → Prop} {xs ys : List V}

theorem change (h : Lists R xs) (e : ∀ x t, R x t ↔ S x t) : Lists S xs := by
  obtain ⟨ts,d,m,hs⟩ := h
  exact ⟨ts,d,m,fun x t => (hs x t).trans (e x t)⟩

theorem nil (e : ∀ x t, ¬ R x t) : Lists R [] :=
  ⟨[],by simp,rfl,fun x t => by simp [e x t]⟩

theorem join (l : Lists R xs) (r : Lists S ys)
    (apart : ∀ x t, R x t → S x t → False)
    (e : ∀ x t, U x t ↔ R x t ∨ S x t) : Lists U (xs ++ ys) := by
  obtain ⟨ts,dt,rfl,ht⟩ := l
  obtain ⟨us,du,rfl,hu⟩ := r
  refine ⟨ts ++ us,dt.append du ?_,List.map_append,?_⟩
  · rw [List.disjoint_left]
    rintro ⟨x,t⟩ xt xu
    exact apart x t ((ht _ _).mp xt) ((hu _ _).mp xu)
  · intro x t
    rw [List.mem_append,ht,hu,e]

def Marked (f : E → E) (R : V → E → Prop) (x : V) (t : E) :=
  ∃ t', R x t' ∧ t = f t'

theorem mark (h : Lists R xs) {f : E → E} (inj : Function.Injective f) :
    Lists (Marked f R) xs := by
  obtain ⟨ts,d,rfl,h⟩ := h
  let g (p : V × E) : V × E := (p.1, f p.2)
  have hg : Function.Injective g := by
    rintro ⟨a,t⟩ ⟨b,u⟩ eq
    change (a, f t) = (b, f u) at eq
    obtain ⟨rfl,h⟩ := Prod.mk.inj eq
    rw [inj h]
  refine ⟨ts.map g,d.map hg,by rw [List.map_map]; rfl,?_⟩
  intro x t
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨y,u⟩,m,hg'⟩
    change (y,f u) = (x,t) at hg'
    cases hg'
    exact ⟨u,(h _ _).mp m,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(x,u),(h _ _).mpr hu,rfl⟩

theorem support (h : Lists R xs) (x : V) : x ∈ xs ↔ ∃ t, R x t := by
  obtain ⟨ts,_,rfl,mem⟩ := h
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨v,t⟩,m,rfl⟩
    exact ⟨t,(mem _ _).mp m⟩
  · rintro ⟨t,ht⟩
    exact ⟨(x,t),(mem _ _).mpr ht,rfl⟩

theorem perm (h : Lists R xs) (h' : Lists R ys) : xs.Perm ys := by
  obtain ⟨ts,d,rfl,mem⟩ := h
  obtain ⟨us,e,rfl,mem'⟩ := h'
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup d e).mpr
  rintro ⟨x,t⟩
  exact (mem x t).trans (mem' x t).symm

/-- The fibre is finite as a consequence of completion. Counting alone
would be insufficient because `Nat.card` also gives zero on infinite types. -/
theorem fibre [DecidableEq V] (h : Lists R xs) (a : V) :
    Finite {t // R a t} ∧ xs.count a = Nat.card {t // R a t} := by
  classical
  obtain ⟨ts,d,rfl,mem⟩ := h
  let sub := ts.filter fun p => p.1 == a
  let S := sub.toFinset
  have hit : ∀ t, (a,t) ∈ S ↔ R a t := by
    intro t
    simp [S,sub,mem]
  have first : ∀ p ∈ S, p.1 = a := by
    intro p hp
    simp only [S,sub,List.mem_toFinset, List.mem_filter, beq_iff_eq] at hp
    exact hp.2
  let iso : {t // R a t} ≃ ↥S :=
    { toFun := fun t => ⟨(a,t.1),(hit _).mpr t.2⟩
      invFun := fun p => ⟨p.val.2,(hit _).mp (by rw [← first p.val p.property]; exact p.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext (first p.val p.property).symm rfl) }
  refine ⟨Finite.of_injective _ iso.injective,?_⟩
  rw [Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_coe,
      List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup (d.filter (fun p => p.1 == a))).symm

end Lists

end Mettapedia.GSLT.Compilation.AnswerSearch
