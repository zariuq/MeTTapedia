module

public import Mettapedia.TypeTheory.IndexedPolynomialRepresentation

/-!
# Constructor congruence and returning along a route

The two sides of a claim may operate in different representations.
Constructor agreement is local to one layer. Each recursive hypothesis
belongs to the index given by its position, which may differ from both
the parent index and a sibling's index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorCongruence

open Mettapedia.TypeTheory IndexedPolynomial

universe u v w z b i s p

section Representation

variable {Base : Type b} {Index : Base → Type i}
  {P : IndexedPolynomial.{b,i,s,p} Base Index}
  {X : ∀ a, Index a → Type u} {Y : ∀ a, Index a → Type v}
  {A : Algebra P X} {B : Algebra P Y}

/-- A candidate between represented families agrees with the canonical
change of representation exactly when it preserves every constructor,
including its payload and the recursive children in their own fibres. -/
theorem transfer_iff (a : Algebra.Representation P A) (d : Algebra.Representation P B)
    (f : ∀ base n, X base n → Y base n) :
    (∀ base n x, f base n x = (a.change d).toEquiv base n x) ↔
    ∀ base n (layer : P.Extension X base n),
      f base n (A.act base n layer) = B.act base n (Extension.map P f layer) := by
  constructor
  · intro h
    have e : f = fun base n x => (a.change d).toEquiv base n x :=
      funext fun base => funext fun n => funext (h base n)
    rw [e]
    exact (a.change d).commutes
  · intro h
    exact a.route_eq_change d ⟨f, h⟩

/-- Only the composite has to preserve constructors. The outward
operation may change indices, swap positions or use a different carrier. -/
theorem fixes_iff (a : Algebra.Representation P A) (f : ∀ base n, X base n → X base n) :
    (∀ base n x, f base n x = x) ↔
    ∀ base n (layer : P.Extension X base n),
      f base n (A.act base n layer) = A.act base n (Extension.map P f layer) := by
  simpa only [Algebra.Representation.change_identity] using transfer_iff a a f

end Representation

namespace Itinerary

/-- A direct trip has no children. A join remembers the intermediate
station. The left and right routes meet there. -/
def routes (S : Type u) : IndexedPolynomial.{0,u,u,0} Unit (fun _ => S × S) where
  Shape _ _ := Option S
  Position
    | none => Empty
    | some _ => Bool
  next := by
    intro _ ab shape
    cases shape with
    | none => exact Empty.elim
    | some k => exact fun side => if side then (k, ab.2) else (ab.1, k)

variable {S : Type u} {T : Type v}

abbrev Path (a b : S) := Fix (routes S) () (a, b)

def hop (a b : S) : Path a b := .roll none (fun i => Empty.elim i)

def join {a b : S} (k : S) (l : Path a k) (r : Path k b) : Path a b :=
  .roll (some k) (fun side => match side with | false => l | true => r)

def stops {a b : S} (x : Path a b) : Option S := (Fix.out (routes S) x).1

/-- Reversal relabels the intermediate stops. The outermost endpoints
are supplied by the caller so even a lossy relabelling can return to
the original fibre. -/
noncomputable def turn (f : S → T) {a b : S} (x : Path a b) :
    ∀ u v : T, Path u v :=
  Fix.fold (routes S) (carrier := fun _ _ => ∀ u v : T, Path u v)
    (fun _ _ layer => by
      obtain ⟨shape, children⟩ := layer
      cases shape with
      | none => exact hop
      | some k => exact fun u v => join (f k) (children true u (f k)) (children false (f k) v))
    () (a,b) x

noncomputable def back (f : S → T) (g : T → S) (_ : Unit) (ab : S × S)
    (x : Fix (routes S) () ab) : Fix (routes S) () ab :=
  turn g (turn f (a := ab.1) (b := ab.2) x (f ab.2) (f ab.1)) ab.1 ab.2

theorem step (f : S → T) (g : T → S) {a k b : S}
    (l : Path a k) (r : Path k b) (h : g (f k) = k) :
    back f g () (a,b) (join k l r) =
      join k (back f g () (a,k) l) (back f g () (k,b) r) := by
  change join (g (f k)) (turn g (turn f l (f k) (f a)) a (g (f k)))
    (turn g (turn f r (f b) (f k)) (g (f k)) b) = _
  rw [h]
  rfl

/-- The composite returns every route, in every fibre, exactly when the
two labels recover each intermediate station. A single join suffices
to expose a bad station. -/
theorem back_iff (f : S → T) (g : T → S) :
    (∀ a b (x : Path a b), back f g () (a,b) x = x) ↔ Function.LeftInverse g f := by
  constructor
  · intro h k
    exact Option.some.inj (congrArg (stops (a := k) (b := k))
      (h k k (join k (hop k k) (hop k k))))
  · intro h
    have full : ∀ base ab x, back f g base ab x = x := by
      apply (fixes_iff (Algebra.Iso.refl (Algebra.initial (routes S))) (back f g)).mpr
      rintro _ ⟨a,b⟩ ⟨shape,children⟩
      cases shape with
      | none =>
        have e : children = fun i => Empty.elim i := funext fun i => Empty.elim i
        rw [e]
        change Fix.roll (polynomial := routes S) (base := ()) (index := (a,b))
          none (fun i => Empty.elim i) = Fix.roll none _
        congr 1
        funext i
        exact Empty.elim i
      | some k =>
        have e : children = fun side =>
            match side with | false => children false | true => children true := by
          funext side
          cases side <;> rfl
        change back f g () (a,b) (.roll (some k) children) = _
        conv => lhs; rw [e]
        refine (step f g (children false) (children true) (h k)).trans ?_
        change join k _ _ = Fix.roll (some k) _
        unfold join
        congr 1
        funext side
        cases side <;> rfl
    exact fun a b => full () (a,b)

noncomputable def reverse {a b : S} (x : Path a b) : Path b a := turn id x b a

theorem double_reverse {a b : S} (x : Path a b) : reverse (reverse x) = x :=
  (back_iff id id).mpr (fun _ => rfl) a b x

theorem lost_stop :
    back (fun _ : Bool => ()) (fun _ => false) () (false,false)
        (join true (hop false true) (hop true false)) ≠
      join true (hop false true) (hop true false) := by
  intro e
  have wrong : some false = some true := congrArg (stops (a := false) (b := false)) e
  contradiction

end Itinerary

#print axioms transfer_iff
#print axioms fixes_iff
#print axioms Itinerary.back_iff
#print axioms Itinerary.double_reverse
#print axioms Itinerary.lost_stop

end Mettapedia.Languages.MeTTa.Relay.ConstructorCongruence
