module

public import Mettapedia.GSLT.Compilation.Correctness.NamedGraph

/-!
# Checking an interpretation of the generator equations

Some categories have effective equality only for arrows accompanied
by finite support. It is enough to know how to combine that support
under composition. The checker reads both paths, checks the specified
endpoints, and compares their actual actions. Ill-typed path equations
are refused independently of whether they would add any relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory

universe u

variable {V E : Type} {C : Type u} [Category.{0} C]

structure ArrowEquality (C : Type u) [Category.{0} C] where
  Support : {X Y : C} → (X ⟶ Y) → Type
  ident : ∀ X, Support (𝟙 X)
  combine : ∀ {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z}, Support a → Support b → Support (a ≫ b)
  compare : ∀ {X Y : C} {a b : X ⟶ Y}, Support a → Support b → Bool
  exact : ∀ {X Y : C} {a b : X ⟶ Y} (p : Support a) (q : Support b), compare p q ↔ a = b

namespace NamedGraph

variable {G : NamedGraph V E} {test : ArrowEquality C}

structure Reading (G : NamedGraph V E) (test : ArrowEquality C) where
  object : V → C
  arrow : ∀ {i j}, G.Link i j → (object i.name ⟶ object j.name)
  support : ∀ {i j} (x : G.Link i j), test.Support (arrow x)

namespace Reading

variable (R : G.Reading test)

abbrev functor := G.paths R.object R.arrow

def supportAt {i : Vertex G} : {j : Vertex G} → (p : Quiver.Path i j) →
    test.Support (R.functor.map (X := i) (Y := j) p)
  | _,.nil => test.ident _
  | _,.cons p e => test.combine (supportAt p) (R.support e)

def named {i j : G.Index} (p : i ⟶ j) : test.Support (R.functor.map p) := R.supportAt p

variable [DecidableEq V]

def check (e : Equation G.Index) : Bool :=
  if l : (G.presentation.read e.source e.left).map Sigma.fst = some e.target then
    if r : (G.presentation.read e.source e.right).map Sigma.fst = some e.target then
      test.compare (R.named (G.presentation.leg _ _ _ l)) (R.named (G.presentation.leg _ _ _ r))
    else false
  else false

def satisfied (e : Equation G.Index) :=
  ∃ (l r : e.source ⟶ e.target),
    G.presentation.read e.source e.left = some ⟨e.target,l⟩ ∧
    G.presentation.read e.source e.right = some ⟨e.target,r⟩ ∧ R.functor.map l = R.functor.map r

theorem check_iff (e : Equation G.Index) : R.check e ↔ R.satisfied e := by
  constructor
  · intro yes
    unfold check at yes
    split at yes
    · rename_i h
      split at yes
      · rename_i g
        exact ⟨_,_,G.presentation.leg_read h,G.presentation.leg_read g,(test.exact _ _).mp yes⟩
      · contradiction
    · contradiction
  · rintro ⟨l,r,seenL,seenR,eq⟩
    unfold check
    split
    · rename_i h
      split
      · rename_i g
        apply (test.exact _ _).mpr
        have first := eq_of_heq (Sigma.mk.inj (Option.some.inj
          ((G.presentation.leg_read h).symm.trans seenL))).2
        have last := eq_of_heq (Sigma.mk.inj (Option.some.inj
          ((G.presentation.leg_read g).symm.trans seenR))).2
        rw [first,last]
        exact eq
      · rename_i no; exact False.elim (no (by rw [seenR];rfl))
    · rename_i no; exact False.elim (no (by rw [seenL];rfl))

def agrees := ∀ n e, G.laws n = some e → R.check (G.equation e)

theorem respects (ok : R.agrees) : G.presentation.Respects R.functor := by
  rintro i j f g ⟨n,l,r,law,left,right⟩
  obtain ⟨e,he,q⟩ := Option.map_eq_some_iff.mp law
  have yes := (R.check_iff _).mp (ok n e he)
  rw [q] at yes
  obtain ⟨a,b,readA,readB,h⟩ := yes
  have first : f = a := eq_of_heq (Sigma.mk.inj (Option.some.inj (left.symm.trans readA))).2
  have last : g = b := eq_of_heq (Sigma.mk.inj (Option.some.inj (right.symm.trans readB))).2
  exact first.symm ▸ last.symm ▸ h

theorem agrees_iff :
    R.agrees ↔ G.presentation.Respects R.functor ∧
      ∀ n e, G.laws n = some e → ∃ l r : G.point e.source ⟶ G.point e.target,
        G.presentation.read (G.point e.source) e.left = some ⟨_,l⟩ ∧
        G.presentation.read (G.point e.source) e.right = some ⟨_,r⟩ := by
  constructor
  · intro ok
    refine ⟨R.respects ok,?_⟩
    intro n e he
    obtain ⟨l,r,hl,hr,_⟩ := (R.check_iff _).mp (ok n e he)
    exact ⟨l,r,hl,hr⟩
  · rintro ⟨respect,typed⟩ n e he
    obtain ⟨l,r,hl,hr⟩ := typed n e he
    apply (R.check_iff _).mpr
    exact ⟨l,r,hl,hr,respect _ _ _ _ ⟨n,e.left,e.right,by
      change (G.laws n).map G.equation = _
      rw [he];rfl,hl,hr⟩⟩

#print axioms supportAt
#print axioms agrees_iff

end Reading
end NamedGraph
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
