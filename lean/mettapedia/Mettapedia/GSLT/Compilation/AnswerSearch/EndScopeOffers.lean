module

public import Mettapedia.GSLT.Compilation.AnswerSearch.EndScope
public import Mettapedia.Machines.Cursor.ScopeWaves
public import Mathlib.Data.Fintype.Sigma

/-!
# Closing several independent private searches

A completed private bag supplies one offer per reply occurrence.
An empty bag supplies a closing offer with no publication. The space
of joint results of the occurrence scheduler is exactly the product
of local observations. This characterizes possible first deliveries,
including equal labels on distinct occurrences. It assumes complete
local bags, so is not a procedure for waiting on a divergent neighbor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags.Offers

open Mettapedia.Machines.Cursor.JointChoices

variable {K A R J : Type}

/-- Retain occurrences by index even after two continuation applications
produce equal labels. -/
def choices (xs : List A) (send : A → R) : List (Option R) :=
  if xs.isEmpty then [none] else xs.map (some ∘ send)

theorem nonempty (xs : List A) (send : A → R) :
    0 < (choices xs send).length := by cases xs <;> simp [choices]

theorem local_iff {f : Task J A} {s : Bag J A} {xs : List A}
    (finished : Finishes f s (xs : Multiset A)) (send : A → R) (r : Option R) :
    r ∈ choices xs send ↔
      match r with
      | none => Finishes f s 0
      | some v => Close f s send v := by
  cases r with
  | none =>
    have eq : Finishes f s 0 ↔ (xs : Multiset A) = 0 :=
      ⟨fun h => Finishes.unique f finished h,fun h => h ▸ finished⟩
    rw [eq]
    cases xs <;> simp [choices]
  | some v =>
    change some v ∈ choices xs send ↔ Close f s send v
    rw [closes f finished]
    cases xs <;> simp [choices,eq_comm]

abbrev Bid (menu : K → List (Option R)) := (k : K) × Fin (menu k).length

def pick {menu : K → List (Option R)} (b : Bid menu) : Option R := (menu b.1).get b.2

def label {menu : K → List (Option R)} : K ⊕ Bid menu → Option R
  | .inl _ => none
  | .inr b => pick b

variable [Fintype K] [DecidableEq K]

/-- Search over actual take/make claims on disjoint owner occurrences. -/
def Joint (menu : K → List (Option R)) (want : K → Option R) : Prop :=
  ∃ chosen : Finset (Bid menu),
    chosen ∈ (claims label (Enclosure.commit Sigma.fst (fun b => (pick b).isSome))).search
      Finset.univ ∅ ∧ ∀ b ∈ chosen, pick b = want b.1

theorem product (menu : K → List (Option R)) (has : ∀ k, 0 < (menu k).length)
    (want : K → Option R) :
    Joint menu want ↔ ∀ k, want k ∈ menu k := by
  have law (chosen : Finset (Bid menu)) :=
    Enclosure.ring (Sigma.fst : Bid menu → K) (fun b => (pick b).isSome) label
      (keys := Finset.univ) (active := Finset.univ) (fun _ _ => Finset.mem_univ _) chosen
  constructor
  · rintro ⟨selected,ok,answers⟩ k
    obtain ⟨⟨j,i⟩,inside,equal⟩ := ((law _).mp ok).2.2
      ⟨k,⟨0,has k⟩⟩ (Finset.mem_univ _)
    change j = k at equal
    subst j
    rw [← show pick (menu := menu) ⟨k,i⟩ = want k from answers _ inside]
    exact List.get_mem _ _
  · intro all
    have choose (k : K) : ∃ i : Fin (menu k).length, (menu k).get i = want k :=
      List.mem_iff_get.mp (all k)
    choose index result using choose
    let choice : K → Bid menu := fun k => ⟨k,index k⟩
    refine ⟨Finset.univ.image choice,(law _).mpr ⟨Finset.subset_univ _,?_,?_⟩,?_⟩
    · intro a ha b hb eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg choice (show i = j from eq)
    · exact fun b _ => ⟨choice b.1,Finset.mem_image_of_mem choice (Finset.mem_univ _),rfl⟩
    · intro b hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      exact result i

theorem close_all {f : Task J A} {s : K → Bag J A} {xs : K → List A}
    (done : ∀ k, Finishes f (s k) (xs k : Multiset A))
    (send : K → A → R) (want : K → Option R) :
    Joint (fun k => choices (xs k) (send k)) want ↔
      ∀ k, match want k with
        | none => Finishes f (s k) 0
        | some v => Close f (s k) (send k) v := by
  rw [product _ (fun k => nonempty (xs k) (send k))]
  exact forall_congr' fun k => local_iff (done k) (send k) (want k)

end Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags.Offers
