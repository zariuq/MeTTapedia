module

public import Mettapedia.Logic.WorldModel.Satisfaction
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Aligning local names by shared observations

Every participant uses a bijective code for a common finite vocabulary.
An encounter supplies one equality between local names. Its record does
not reveal the common name. A world is a possible family of dictionaries;
a query asks if two local names agree. Exact translation requires uniqueness
only up to simultaneous renaming. It is not inference of a privileged code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ReferenceAlignment

open Mettapedia.Logic.TheoryModel

variable {I A E : Type*}

abbrev Dictionaries (I A : Type*) := I → Equiv.Perm A

structure Query (I A : Type*) where
  left : I
  localLeft : A
  right : I
  localRight : A

def agrees (d : Dictionaries I A) (q : Query I A) :=
  d q.left q.localLeft = d q.right q.localRight

/-- The designer records which common example was presented. The
    participants receive only the pair of corresponding local names. -/
structure Plan (I A E : Type*) where
  left : E → I
  right : E → I
  exampleAt : E → A

namespace Plan

variable (P : Plan I A E) (d : Dictionaries I A)

def record (e : E) : Query I A :=
  ⟨P.left e, (d (P.left e)).symm (P.exampleAt e),
   P.right e, (d (P.right e)).symm (P.exampleAt e)⟩

def evidence := Set.range (P.record d)

def pins (g : Dictionaries I A) :=
  ∀ e, g (P.left e) (P.exampleAt e) = g (P.right e) (P.exampleAt e)

def aligns := ∀ g, P.pins g → ∀ i j, g i = g j

def determines :=
  ∀ q, agrees d q → Entails agrees (P.evidence d) q

theorem possible : d ∈ models agrees (P.evidence d) := by
  rintro _ ⟨e,rfl⟩
  simp [agrees,record]

theorem consistent (g : Dictionaries I A) :
    g ∈ models agrees (P.evidence d) ↔ P.pins (fun i => (d i).symm.trans (g i)) := by
  constructor
  · intro ok e
    exact ok (show P.record d e ∈ P.evidence d from ⟨e,rfl⟩)
  · rintro ok _ ⟨e,rfl⟩
    exact ok e

theorem same_world (h : P.aligns) {g : Dictionaries I A}
    (ok : g ∈ models agrees (P.evidence d)) (q : Query I A) :
    agrees g q ↔ agrees d q := by
  let change := fun i => (d i).symm.trans (g i)
  have link : change q.left = change q.right := h _ ((P.consistent d g).mp ok) _ _
  have act (i : I) (x : A) : g i x = change i (d i x) := by simp [change]
  rw [agrees,agrees,act q.left,act q.right,link]
  exact (change q.right).injective.eq_iff

/-- Asking for all true translations suffices; after alignment every
    false translation is ruled out as well. The reference family itself
    always satisfies the records. -/
theorem determines_iff : P.determines d ↔ P.aligns := by
  constructor
  · intro all g eq i j
    let world : Dictionaries I A := fun u => (d u).trans (g u)
    have ok : world ∈ models agrees (P.evidence d) := by
      rw [P.consistent]
      intro e
      simpa [world] using eq e
    ext x
    let q : Query I A := ⟨i,(d i).symm x,j,(d j).symm x⟩
    have right := all q (by simp [agrees,q]) ok
    simpa [agrees,q,world] using right
  intro h q yes _ ok
  exact (P.same_world d h ok q).mpr yes

theorem answer_exact (h : P.aligns) (q : Query I A) :
    (Satisfaction.answer agrees (P.evidence d) q).refuting = ∅ ↔ agrees d q := by
  constructor
  · intro no
    by_contra neg
    have bad : d ∈ (Satisfaction.answer agrees (P.evidence d) q).refuting := ⟨P.possible d,neg⟩
    rw [no] at bad
    exact bad
  intro yes
  exact Set.eq_empty_of_forall_notMem fun _ against =>
    against.2 ((P.determines_iff d).mpr h _ yes against.1)

/-- No cut separates the observers if we keep only encounters
    carrying either of the two indicated names. -/
def connected (a b : A) :=
  ∀ c : I → Bool,
    (∀ e, P.exampleAt e = a ∨ P.exampleAt e = b →
      c (P.left e) = c (P.right e)) → ∀ i j, c i = c j

theorem cuts (h : P.aligns) {a b : A} (diff : a ≠ b) : P.connected a b := by
  classical
  intro c agree i j
  let g : Dictionaries I A := fun u => if c u then Equiv.swap a b else Equiv.refl A
  have pins : P.pins g := by
    intro e
    by_cases active : P.exampleAt e = a ∨ P.exampleAt e = b
    · simp [g,agree e active]
    push Not at active
    rcases active with ⟨na,nb⟩
    cases l : c (P.left e) <;> cases r : c (P.right e) <;>
      simp [g,l,r,Equiv.swap_apply_of_ne_of_ne na nb]
  have fixed := DFunLike.congr_fun (h _ pins i j) a
  cases p : c i <;> cases q : c j <;> simp [g,p,q,diff,diff.symm] at fixed ⊢

theorem parity {a b : A} (joined : P.connected a b) (base : I) :
    Function.Injective (fun c : I → Bool =>
      (c base, fun e : {e // P.exampleAt e = a ∨ P.exampleAt e = b} =>
        Bool.xor (c (P.left e)) (c (P.right e)))) := by
  intro c d h
  obtain ⟨eq,values⟩ := Prod.mk.inj h
  let diff (i : I) := Bool.xor (c i) (d i)
  have constant : ∀ i j, diff i = diff j := by
    apply joined
    intro e mem
    have same := congrFun values ⟨e,mem⟩
    change Bool.xor (c (P.left e)) (c (P.right e)) =
      Bool.xor (d (P.left e)) (d (P.right e)) at same
    have rectangle : ∀ p q r s : Bool, Bool.xor p q = Bool.xor r s →
        Bool.xor p r = Bool.xor q s := by decide
    exact rectangle _ _ _ _ same
  funext i
  have pair := constant i base
  simpa [diff,eq] using pair

theorem lower [Fintype I] [Fintype E] [DecidableEq A] (base : I)
    {a b : A} (joined : P.connected a b) :
    Fintype.card I ≤ 1 + Fintype.card {e // P.exampleAt e = a ∨ P.exampleAt e = b} := by
  classical
  have size := Fintype.card_le_of_injective _ (P.parity joined base)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
      ← Nat.pow_succ',Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at size
  omega

/-- Pair each reference label with its successor in a cycle. Every
    contact is then counted twice, once from each end of this pairing. -/
theorem cost [Fintype I] [Fintype E] [Fintype A] (base : I) (h : P.aligns)
    (many : 1 < Fintype.card A) :
    Fintype.card A * (Fintype.card I - 1) ≤ 2 * Fintype.card E := by
  classical
  have : NeZero (Fintype.card A) := ⟨by omega⟩
  let r := Fintype.equivFin A
  let shift := r.trans ((Equiv.addRight (1 : Fin (Fintype.card A))).trans r.symm)
  have different (a) : a ≠ shift a := by
    intro eq
    have e : r a = r a + 1 := by simpa [shift] using congrArg r eq
    have bad : (1 : Fin (Fintype.card A)) = 0 := by
      apply add_left_cancel (a := r a)
      simpa using e.symm
    have tiny := congrArg Fin.val bad
    simp at tiny
    omega
  let count := fun a => Fintype.card {e // P.exampleAt e = a}
  have total : ∑ a, count a = Fintype.card E := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv P.exampleAt), Fintype.card_sigma]
  have each (a : A) : Fintype.card I - 1 ≤ count a + count (shift a) := by
    have pair := P.lower base (P.cuts h (different a))
    have cap := Fintype.card_subtype_or (fun e => P.exampleAt e = a)
      (fun e => P.exampleAt e = shift a)
    exact (Nat.sub_le_iff_le_add'.mpr pair).trans cap
  have all := Finset.sum_le_sum (s := Finset.univ) (fun a _ => each a)
  simpa only [Finset.sum_add_distrib,Equiv.sum_comp shift count,total,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,two_mul] using all

section Hub

variable (root : I)

/-- Direct contacts are written with the distinguished participant first. -/
def hub := ∀ e, P.left e = root

def labels (i : I) := Set.range fun e : {e // P.right e = i} => P.exampleAt e

theorem hub_iff (star : P.hub root) :
    P.aligns ↔ ∀ i, i ≠ root → (P.labels i)ᶜ.Subsingleton := by
  classical
  constructor
  · intro h i different a absentA b absentB
    by_contra ne
    have same := P.cuts h ne (fun j => decide (j = i))
    have agreement (e : E) (active : P.exampleAt e = a ∨ P.exampleAt e = b) :
        decide (P.left e = i) = decide (P.right e = i) := by
      have outside : P.right e ≠ i := by
        intro hit
        rcases active with eq|eq
        · exact absentA ⟨⟨e,hit⟩,eq⟩
        exact absentB ⟨⟨e,hit⟩,eq⟩
      simp [star e,different.symm,outside]
    simpa [different.symm] using same agreement i root
  intro coverage g ok i j
  have all (r : I) : g r = g root := by
    by_cases atBase : r = root
    · rw [atBase]
    have seen (x : A) (known : x ∈ P.labels r) : g r x = g root x := by
      obtain ⟨⟨e,atR⟩,eq⟩ := known
      have hit := ok e
      rw [star e, atR] at hit
      exact eq ▸ hit.symm
    apply Equiv.ext
    intro x
    by_cases tested : x ∈ P.labels r
    · exact seen x tested
    obtain ⟨y,ey⟩ := (g root).surjective (g r x)
    by_cases visible : y ∈ P.labels r
    · exact (tested ((g r).injective ((seen y visible).trans ey) ▸ visible)).elim
    have eq : y = x := coverage r atBase visible tested
    exact (eq ▸ ey.symm : g r x = g root x)
  exact (all i).trans (all j).symm

theorem hub_cost [Fintype I] [Fintype A] [Fintype E]
    (star : P.hub root) (ok : P.aligns) :
    (Fintype.card I - 1) * (Fintype.card A - 1) ≤ Fintype.card E := by
  classical
  let count := fun i => Fintype.card {e // P.right e = i}
  have total : ∑ i, count i = Fintype.card E := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv P.right), Fintype.card_sigma]
  have each (i : I) (away : i ≠ root) : Fintype.card A - 1 ≤ count i := by
    have slack : Fintype.card {x // ¬ x ∈ P.labels i} ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => Subtype.ext
        ((P.hub_iff root star).mp ok i away x.property y.property)
    rw [Fintype.card_subtype_compl] at slack
    have enough : Fintype.card A - 1 ≤ Fintype.card {x // x ∈ P.labels i} := by omega
    let record : {e // P.right e = i} → {x // x ∈ P.labels i} :=
      fun e => ⟨P.exampleAt e,⟨e,rfl⟩⟩
    refine enough.trans (Fintype.card_le_of_surjective record ?_)
    rintro ⟨_,e,rfl⟩
    exact ⟨e,rfl⟩
  let rest := Finset.univ.erase root
  have bound : ∑ _i ∈ rest, (Fintype.card A - 1) ≤ ∑ i ∈ rest, count i :=
    Finset.sum_le_sum (fun i hi => each i (Finset.mem_erase.mp hi).1)
  simp only [Finset.sum_const,rest,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,smul_eq_mul] at bound
  rw [← total,← Finset.sum_erase_add _ _ (Finset.mem_univ root)]
  exact bound.trans (Nat.le_add_right _ _)

def spokes (reserved : A) :
    Plan I A ({i // i ≠ root} × {a // a ≠ reserved}) where
  left _ := root
  right e := e.1
  exampleAt e := e.2

theorem spokes_align (reserved : A) : (spokes root reserved).aligns := by
  apply ((spokes root reserved).hub_iff root (fun _ => rfl)).mpr
  intro i away
  have omitted (x : A) (miss : x ∉ (spokes root reserved).labels i) : x = reserved := by
    by_contra another
    exact miss ⟨⟨(⟨i,away⟩,⟨x,another⟩),rfl⟩,rfl⟩
  intro a ha b hb
  exact (omitted a ha).trans (omitted b hb).symm

theorem spokes_attain [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] (reserved : A) :
    Fintype.card ({i // i ≠ root} × {a // a ≠ reserved}) =
      (Fintype.card I - 1) * (Fintype.card A - 1) := by
  rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i = root),
    Fintype.card_subtype_compl (fun a => a = reserved)]
  simp

end Hub

namespace Controls

/-- Two local names are enough to exhibit the difference between
    observing the same anchor twice and connecting a new observer. -/
def chain : Plan (Fin 3) Bool Bool where
  left i := if i then 1 else 0
  right i := if i then 2 else 1
  exampleAt _ := false

def repeated : Plan (Fin 3) Bool Bool where
  left _ := 0
  right _ := 1
  exampleAt i := i

theorem two_names {f g : Equiv.Perm Bool} (one : f false = g false) : f = g := by
  ext i
  cases i
  · exact one
  have a : f true ≠ f false := f.injective.ne (by decide)
  have b : g true ≠ g false := g.injective.ne (by decide)
  rw [one] at a
  exact (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j) _ _ _ a b

theorem enough : chain.aligns := by
  intro g h i j
  have a : g 0 = g 1 := two_names (h false)
  have b : g 1 = g 2 := two_names (h true)
  have all (r : Fin 3) : g r = g 2 := by
    have e : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact a.trans b
    · exact b
    rfl
  exact (all i).trans (all j).symm

theorem isolated : ¬ repeated.aligns := by
  intro h
  have bad := repeated.cuts h (by decide : false ≠ true) (fun i => decide (i = 2))
    (fun _ _ => rfl) 0 2
  exact (by decide : false ≠ true) bad

end Controls

end Plan

end Mettapedia.Logic.WorldModel.ReferenceAlignment
