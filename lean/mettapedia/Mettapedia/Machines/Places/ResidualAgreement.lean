module

public import Mettapedia.Machines.Places.ResidualHeads
public import Mettapedia.Machines.LiveImageRegions

/-!
# Comparing strictly before weak-head evaluation finishes

If two surrounding computations reach the same residual, any
equivalence respecting head contractions must relate the inputs.
For a deterministic head service the converse holds. The two
allowances are independent. There is no termination hypothesis.

The finite workers are positive shortcuts. Failing to meet at the
chosen point makes no assertion about equality or inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Whnf.Residual

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {role : H → HeadRole}

variable (svc : HeadService V role) (b : B) (d : Nat)

abbrev Contract (x y : T) := svc.sourceStep b d x = some y

def Agrees (x y : T) :=
  ∀ relation : T → T → Prop, Equivalence relation →
    Contract svc b d ≤ relation → relation x y

theorem join_is_equivalence :
    Equivalence (Relation.Join (SourceReduces svc b d)) := by
  apply Relation.equivalence_join_reflTransGen
  intro a x y left right
  have eq := Option.some.inj (left.symm.trans right)
  subst y
  exact ⟨x,.refl,.refl⟩

theorem agrees_iff (x y : T) :
    Agrees svc b d x y ↔ Relation.Join (SourceReduces svc b d) x y := by
  refine ⟨fun h => h _ (join_is_equivalence ..) ?_,?_⟩
  · exact fun _ z step => ⟨z,.single step,.refl⟩
  · intro together r equiv closed
    exact Relation.join_le_of_equivalence_of_le equiv
      (Relation.reflTransGen_le_of_equivalence_of_le equiv closed) _ _ together

variable [DecidableEq H] {p q : Place Node H}

def meet (left right : Nat) (p q : Place Node H) : Bool :=
  eqPlaceAt V b d (atStep svc b d p left) d (atStep svc b d q right)

theorem meet_iff (hp : p.Valid S d) (hq : q.Valid S d) (left right : Nat) :
    meet svc b d left right p q ↔
      denoteAt V b d (atStep svc b d p left) = denoteAt V b d (atStep svc b d q right) := by
  have x := (atStep_spec svc b d hp left).1
  have y := (atStep_spec svc b d hq right).1
  exact eqPlaceAt_iff V b x.1 x.2 y.1 y.2

theorem greatest (hp : p.Valid S d) (hq : q.Valid S d) :
    (∃ i j, meet svc b d i j p q = true) ↔
      Agrees svc b d (denoteAt V b d p) (denoteAt V b d q) := by
  rw [agrees_iff]
  constructor
  · rintro ⟨i,j,hit⟩
    have same := (meet_iff svc b d hp hq _ _).mp hit
    exact ⟨_,(atStep_spec svc b d hp i).2,same.symm ▸ (atStep_spec svc b d hq j).2⟩
  · rintro ⟨z,left,right⟩
    obtain ⟨i,a⟩ := (atStep_exact svc b d hp _).mpr left
    obtain ⟨j,b'⟩ := (atStep_exact svc b d hq _).mpr right
    exact ⟨i,j,(meet_iff svc b d hp hq _ _).mpr (a.trans b'.symm)⟩

theorem start (p q : Place Node H) :
    meet svc b d 0 0 p q = eqPlaceAt V b d p d q := rfl

namespace Live

open Mettapedia.TypeTheory Mettapedia.TypeTheory.IndexedPolynomial
open Cursor Cursor.LiveAdmission

variable {World Port : Type}

/-- Store, level and operand interpretation are read in the current
world. A cached answer cannot choose those inputs for its next caller. -/
structure Reader (V : Backing S B Node) (World Port : Type) where
  store : World → B
  depth : World → Nat
  cell : World → Port → Place Node H
  valid : ∀ w i, (cell w i).Valid S (depth w)

variable (input : Reader V World Port) (test : World → T → T → Bool)
  (update : World → Port × Port → Bool → World)

def meaning (w : World) (i : Port) :=
  denoteAt V (input.store w) (input.depth w) (input.cell w i)

def reference : Provider (ImageAgreement.Live.protocol Port) where
  State _ _ := World
  step world request :=
    let answer := test world (meaning input world request.1) (meaning input world request.2)
    ⟨answer, update world request answer⟩

variable (client : ∀ w, Equivalence (fun x y => test w x y = true))
  (contracts : ∀ w, Contract svc (input.store w) (input.depth w) ≤
    (fun x y => test w x y = true))

include client contracts in
theorem accepted {w : World} {i j : Nat} {x y : Port}
    (hit : meet svc (input.store w) (input.depth w) i j (input.cell w x) (input.cell w y)) :
    test w (meaning input w x) (meaning input w y) = true :=
  (greatest svc _ _ (input.valid w x) (input.valid w y)).mp ⟨i,j,hit⟩
    (fun a b => test w a b = true) (client w) (contracts w)

def worker (client : ∀ w, Equivalence (fun x y => test w x y = true))
    (contracts : ∀ w, Contract svc (input.store w) (input.depth w) ≤
      (fun x y => test w x y = true))
    (left right : Nat) : PartialWorker (reference input test update) where
  attempt w request :=
    if meet svc (input.store w) (input.depth w) left right
        (input.cell w request.1) (input.cell w request.2)
    then some ⟨true,update w request true⟩
    else none
  correct := by
    intro base index w request response event
    dsimp only at event
    split at event
    · rename_i hit
      cases event
      simp only [reference,accepted svc input test client contracts hit]
    · contradiction

end Live

end Mettapedia.Machines.Places.Whnf.Residual
