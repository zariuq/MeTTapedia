module

public import Mettapedia.SetTheory.Hyperuniverse.PositiveFactors

/-!
# Witnesses for failed inclusion

A named challenge gives one parameter to test on both sides. A free
challenge specifies only the self-bit and a list of mandatory members.
The receiver can check it without constructing the point. The proof
produces a point away from both finite lists of exceptions and realizes
the two requested readings there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveFactors

open Mettapedia.Data
open PositivePlans (Table Exact)

variable {P : Type} {v : P → N} {k : Table P}

def label (k : Table P) : Option P → Option P → Bool
  | none, none => true
  | some p, some q => k.same p q
  | _, _ => false

theorem label_iff (h : Exact k v) (a b : Option P) :
    label k a b = true ↔ Option.map v a = Option.map v b := by
  cases a <;> cases b <;> simp [label,h.same]

def checkAt (k : Table P) (f : Form P) (p : P) :=
  f.names.any (fun a => k.same a p) ||
    f.test.eval (fun a => k.mem (a.getD p) p)

theorem checkAt_iff (h : Exact k v) (f : Form P) (p : P) :
    checkAt k f p = true ↔ Accepts v f (v p) := by
  simp only [checkAt,Accepts,Bool.or_eq_true,List.any_eq_true,h.same]
  apply or_congr Iff.rfl
  refine PositiveTest.eval_iff ?_ _
  rintro (_|a) <;> exact h.mem _ _

inductive Witness (P : Type) where
  | named (p : P)
  | fresh (requirements : List (Option P))

def passes (k : Table P) (xs : List (Option P)) (t : Test P) : Bool :=
  t.eval fun a => xs.any fun b => label k b a

theorem passes_iff (h : Exact k v) (xs : List (Option P)) (t : Test P) :
    passes k xs t = true ↔
      t.Holds (PositiveTest.marks (Option.map v) xs ∘ Option.map v) := by
  apply PositiveTest.eval_iff
  intro a
  simp [PositiveTest.marks,label_iff h]

def verify (k : Table P) (f g : Form P) : Witness P → Bool
  | .named p => checkAt k f p && !(checkAt k g p)
  | .fresh xs => passes k xs f.test && !(passes k xs g.test)

theorem verify_sound (h : Exact k v) (f g : Form P) (w : Witness P)
    (accepted : verify k f g w = true) :
    ∃ x, member x (value v f) ∧ ¬member x (value v g) := by
  simp only [mem_value]
  cases w with
  | named p =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,checkAt_iff h,
      checkAt_iff h] at accepted
    exact ⟨_,accepted⟩
  | fresh xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,passes_iff h,
      passes_iff h] at accepted
    let bits := PositiveTest.marks (Option.map v) xs
    obtain ⟨x,outside,law⟩ := realizes v (f.names ++ g.names) (f.test.atoms ++ g.test.atoms) bits
    refine ⟨x,Or.inr ?_,?_⟩
    · exact (f.test.congr (z := bits ∘ Option.map v) fun a ha =>
        law a (List.mem_append_left _ ha)).mpr accepted.1
    · rintro (⟨a,ha,e⟩|hit)
      · exact outside a (List.mem_append_right _ ha) e
      · exact accepted.2 ((g.test.congr (w := reading v x) fun a ha =>
          law a (List.mem_append_right _ ha)).mp hit)

def separate (k : Table P) (f g : Form P) : Option (Witness P) :=
  match f.names.find? (fun p => !(checkAt k g p)) with
  | some p => some (.named p)
  | none => (PositiveTest.distinguish (label k) f.test g.test).map Witness.fresh

theorem separate_verified (h : Exact k v) (f g : Form P) {w : Witness P}
    (returned : separate k f g = some w) : verify k f g w = true := by
  unfold separate at returned
  split at returned
  · rename_i p found
    cases returned
    rw [verify,Bool.and_eq_true]
    have failed := List.find?_some found
    exact ⟨(checkAt_iff h ..).mpr (Or.inl ⟨p,List.mem_of_find?_eq_some found,rfl⟩),failed⟩
  · obtain ⟨xs,diff,rfl⟩ := Option.map_eq_some_iff.mp returned
    obtain ⟨_,accept,deny⟩ := PositiveTest.difference (label_iff h) diff
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,passes_iff h,passes_iff h]
    exact ⟨accept,deny⟩

theorem included (h : Exact k v) (f g : Form P) :
    separate k f g = none ↔ ∀ x, member x (value v f) → member x (value v g) := by
  rw [included_iff,separate]
  split
  · rename_i p found
    exact iff_of_false (by simp) fun yes => by
      have fail := List.find?_some found
      rw [(checkAt_iff h ..).mpr (yes.1 p (List.mem_of_find?_eq_some found))] at fail
      contradiction
  · rename_i missing
    rw [Option.map_eq_none_iff,PositiveTest.no_difference_iff (label_iff h)]
    refine (and_iff_right ?_).symm
    intro p hp
    have := List.find?_eq_none.mp missing p hp
    exact (checkAt_iff h ..).mp (by simpa using this)

theorem uncovered (h : Exact k v) (f g : Form P) :
    (∃ w, verify k f g w = true) ↔ ∃ x, member x (value v f) ∧ ¬member x (value v g) := by
  constructor
  · rintro ⟨w,ok⟩
    exact verify_sound h _ _ w ok
  · rintro ⟨x,yes,no⟩
    cases e : separate k f g with
    | none => exact (no ((included h _ _).mp e x yes)).elim
    | some w => exact ⟨w,separate_verified h _ _ e⟩

end Mettapedia.SetTheory.Hyperuniverse.PositiveFactors
