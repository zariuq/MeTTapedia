module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Filter

/-!
# Declaration keys and source occurrences

An interpretation supplies the key and meaning of each source occurrence.
The finite set of meanings at a key distinguishes absence, agreement and
conflict. Source positions can be part of a key where order is meaningful;
for a named constructor they can instead be evidence carried by its occurrence.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DeclarationKeys

variable {D K V : Type*} [DecidableEq K] [DecidableEq V]

def meaningsAt (key : D → K) (meaning : D → V) (s : Multiset D) (k : K) : Finset V :=
  ((s.filter (fun d => key d = k)).map meaning).toFinset

theorem mem_meaningsAt (key : D → K) (meaning : D → V) (s : Multiset D) (k : K) (v : V) :
    v ∈ meaningsAt key meaning s k ↔ ∃ d ∈ s, key d = k ∧ meaning d = v := by
  simp [meaningsAt, and_assoc]

theorem combine (key : D → K) (meaning : D → V) (s t : Multiset D) (k : K) :
    meaningsAt key meaning (s + t) k = meaningsAt key meaning s k ∪ meaningsAt key meaning t k := by
  ext v
  simp only [mem_meaningsAt, Multiset.mem_add, Finset.mem_union]
  grind

/-- Single-valuedness is exactly agreement between witnesses, including ones
in different parts of the source. It is not uniqueness of the witnesses. -/
theorem functional_iff (key : D → K) (meaning : D → V) (s : Multiset D) :
    (∀ k, (meaningsAt key meaning s k).card ≤ 1) ↔
      ∀ a ∈ s, ∀ b ∈ s, key a = key b → meaning a = meaning b := by
  constructor
  · intro h a ha b hb hab
    exact Finset.card_le_one.mp (h (key b)) _ ((mem_meaningsAt ..).2 ⟨a, ha, hab, rfl⟩)
      _ ((mem_meaningsAt ..).2 ⟨b, hb, rfl, rfl⟩)
  · intro h k
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a, ha, hak, rfl⟩ := (mem_meaningsAt ..).1 hx
    obtain ⟨b, hb, hbk, rfl⟩ := (mem_meaningsAt ..).1 hy
    exact h a ha b hb (hak.trans hbk.symm)

theorem repeat_assertions (key : D → K) (meaning : D → V) (s : Multiset D) (k : K) :
    meaningsAt key meaning (s + s) k = meaningsAt key meaning s k := by
  simp [combine]

private def sites (second : String) : Multiset (Nat × String × String) :=
  {(4, "Cons", "A"), (19, "Cons", second)}

example : (meaningsAt (·.2.1) (·.2.2) (sites "A") "Cons").card = 1 := by decide
example : (meaningsAt (·.2.1) (·.2.2) (sites "B") "Cons").card = 2 := by decide
example : (meaningsAt (·.2.1) (·.2.2) (sites "A") "Nil").card = 0 := by decide

#print axioms combine
#print axioms functional_iff
#print axioms repeat_assertions

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DeclarationKeys
