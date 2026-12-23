module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Function

/-!
# Inclusion of positive tests without distributing products

A valuation belongs to the free choice of a semantic vocabulary.
Two names need not be distinct in that vocabulary. A counterexample
can always be represented by one list of occurrences in the antecedent.
A conjunction passes the rest of the test as a continuation. A
disjunction tries the other branch only if no witness was returned.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data

universe u v w

inductive PositiveTest (A : Type u) where
  | none
  | all
  | atom (a : A)
  | both (a b : PositiveTest A)
  | either (a b : PositiveTest A)

namespace PositiveTest

variable {A : Type u} {B : Type v} {C : Type w}

def Holds (w : A → Prop) : PositiveTest A → Prop
  | .none => False
  | .all => True
  | .atom a => w a
  | .both p q => Holds w p ∧ Holds w q
  | .either p q => Holds w p ∨ Holds w q

def eval (w : A → Bool) : PositiveTest A → Bool
  | .none => false
  | .all => true
  | .atom a => w a
  | .both p q => eval w p && eval w q
  | .either p q => eval w p || eval w q

theorem eval_iff {test : A → Bool} {w : A → Prop}
    (exactly : ∀ a, test a = true ↔ w a) (p : PositiveTest A) :
    p.eval test = true ↔ p.Holds w := by
  induction p <;> simp_all [eval,Holds]

theorem mono (p : PositiveTest A) {w z : A → Prop}
    (sub : ∀ a, w a → z a) (hit : p.Holds w) : p.Holds z := by
  induction p with
  | none => contradiction
  | all => trivial
  | atom a => exact sub a hit
  | both _ _ a b => exact ⟨a hit.1,b hit.2⟩
  | either _ _ a b => exact Or.imp a b hit

def atoms : PositiveTest A → List A
  | .none | .all => []
  | .atom a => [a]
  | .both p q | .either p q => atoms p ++ atoms q

theorem congr (p : PositiveTest A) {w z : A → Prop}
    (agree : ∀ a ∈ p.atoms, w a ↔ z a) : p.Holds w ↔ p.Holds z := by
  induction p with
  | none | all => rfl
  | atom a => exact agree a List.mem_cons_self
  | both _ _ a b =>
    exact and_congr (a fun _ h => agree _ (List.mem_append_left _ h))
      (b fun _ h => agree _ (List.mem_append_right _ h))
  | either _ _ a b =>
    exact or_congr (a fun _ h => agree _ (List.mem_append_left _ h))
      (b fun _ h => agree _ (List.mem_append_right _ h))

def search : PositiveTest A → (List A → Option C) → List A → Option C
  | .none, _, _ => Option.none
  | .all, k, xs => k xs
  | .atom a, k, xs => k (a :: xs)
  | .both p q, k, xs => search p (search q k) xs
  | .either p q, k, xs => search p k xs <|> search q k xs

def Extends (v : A → B) (xs : List A) (w : B → Prop) : Prop :=
  ∀ a ∈ xs, w (v a)

theorem exhausted (p : PositiveTest A) (v : A → B) (goal : (B → Prop) → Prop)
    (k : List A → Option C)
    (law : ∀ ys, k ys = Option.none ↔ ∀ w, Extends v ys w → goal w)
    (xs : List A) :
    p.search k xs = Option.none ↔ ∀ w, Extends v xs w → p.Holds (w ∘ v) → goal w := by
  induction p generalizing goal k xs with
  | none => simp [search,Holds]
  | all => simp [search,Holds,law]
  | atom a =>
    rw [search,law]
    apply forall_congr'
    intro w
    simp [Extends,Holds]
    exact ⟨fun h x y => h y x,fun h y x => h x y⟩
  | both p q left right =>
    rw [search,left (fun w => q.Holds (w ∘ v) → goal w) _ (right goal k law)]
    simp [Holds]
  | either p q left right =>
    have alt (x y : Option C) : (x <|> y) = Option.none ↔ x = Option.none ∧ y = Option.none := by
      cases x <;> simp
    rw [search,alt,left goal k law,right goal k law]
    simp only [Holds]
    exact ⟨fun ⟨l,r⟩ w h test => test.elim (l w h) (r w h),
      fun h => ⟨fun w ex a => h w ex (.inl a),fun w ex b => h w ex (.inr b)⟩⟩

/-- Every returned branch consists only of input atoms and makes
the antecedent true, for every valuation extending the branch. -/
theorem witness (p : PositiveTest A) (v : A → B) {k : List A → Option C}
    {xs : List A} {r : C} (ok : p.search k xs = some r) :
    ∃ ys, k ys = some r ∧ ys ⊆ xs ++ p.atoms ∧
      ∀ w, Extends v ys w → Extends v xs w ∧ p.Holds (w ∘ v) := by
  induction p generalizing k xs with
  | none => contradiction
  | all => exact ⟨xs,ok,List.subset_append_left ..,fun _ e => ⟨e,trivial⟩⟩
  | atom a =>
    refine ⟨a :: xs,ok,?_,fun w h => ?_⟩
    · intro b hb
      simp only [atoms,List.mem_append,List.mem_singleton]
      exact (List.mem_cons.mp hb).symm
    · exact ⟨fun b hb => h b (List.mem_cons_of_mem _ hb),h a List.mem_cons_self⟩
  | both p q left right =>
    rw [search] at ok
    obtain ⟨m,hit,sub,first⟩ := left ok
    obtain ⟨ys,yes,sub',second⟩ := right hit
    refine ⟨ys,yes,?_,?_⟩
    · intro b hb
      simp only [atoms,← List.append_assoc]
      exact List.mem_append.mpr ((List.mem_append.mp (sub' hb)).imp (fun h => sub h) id)
    · intro w ex
      obtain ⟨x,qok⟩ := second w ex
      obtain ⟨base,pok⟩ := first w x
      exact ⟨base,pok,qok⟩
  | either p q left right =>
    rw [search] at ok
    cases e : search p k xs with
    | none =>
      rw [e] at ok
      obtain ⟨ys,yes,sub,last⟩ := right ok
      refine ⟨ys,yes,fun b hb => ?_,fun w h => (last w h).imp id Or.inr⟩
      exact List.mem_append.mpr ((List.mem_append.mp (sub hb)).imp id (List.mem_append_right _))
    | some y =>
      rw [e] at ok
      cases ok
      obtain ⟨ys,yes,sub,last⟩ := left e
      refine ⟨ys,yes,fun b hb => ?_,fun w h => (last w h).imp id Or.inl⟩
      exact List.mem_append.mpr ((List.mem_append.mp (sub hb)).imp id (List.mem_append_left _))

variable {v : A → B} {eq : A → A → Bool}

def marks (v : A → B) (xs : List A) (b : B) : Prop :=
  ∃ a ∈ xs, v a = b

theorem marked (v : A → B) (xs : List A) : Extends v xs (marks v xs) :=
  fun a h => ⟨a,h,rfl⟩

def probe (eq : A → A → Bool) (q : PositiveTest A) (xs : List A) : Option (List A) :=
  if q.eval (fun b => xs.any fun a => eq a b) then Option.none else some xs

def distinguish (eq : A → A → Bool) (p q : PositiveTest A) : Option (List A) :=
  p.search (probe eq q) []

theorem probe_iff (exactly : ∀ a b, eq a b = true ↔ v a = v b)
    (q : PositiveTest A) (xs : List A) :
    probe eq q xs = Option.none ↔ q.Holds (marks v xs ∘ v) := by
  have h (b : A) : (xs.any fun a => eq a b) = true ↔ (marks v xs ∘ v) b := by
    simp [marks,exactly]
  rw [← eval_iff h,probe]
  split <;> simp_all

def Entails (v : A → B) (p q : PositiveTest A) : Prop :=
  ∀ w : B → Prop, p.Holds (w ∘ v) → q.Holds (w ∘ v)

theorem no_difference_iff (exactly : ∀ a b, eq a b = true ↔ v a = v b)
    (p q : PositiveTest A) :
    distinguish eq p q = Option.none ↔ Entails v p q := by
  have law (xs : List A) :
      probe eq q xs = Option.none ↔ ∀ w, Extends v xs w → q.Holds (w ∘ v) := by
    rw [probe_iff exactly]
    refine ⟨?_,fun h => h _ (marked v xs)⟩
    intro hit w ex
    refine q.mono ?_ hit
    rintro a ⟨b,hb,e⟩
    change w (v a)
    rw [← e]
    exact ex b hb
  rw [distinguish,exhausted p v (fun w => q.Holds (w ∘ v)) _ law]
  simp [Extends,Entails]

theorem difference (exactly : ∀ a b, eq a b = true ↔ v a = v b)
    {p q : PositiveTest A} {xs : List A} (ok : distinguish eq p q = some xs) :
    xs ⊆ p.atoms ∧ p.Holds (marks v xs ∘ v) ∧ ¬q.Holds (marks v xs ∘ v) := by
  obtain ⟨ys,hit,sub,law⟩ := witness p v ok
  have bad : probe eq q ys ≠ Option.none := by rw [hit]; simp
  unfold probe at hit
  split at hit
  · contradiction
  · cases hit
    exact ⟨by simpa using sub,(law _ (marked v xs)).2,mt (probe_iff exactly _ _).mpr bad⟩

/-- Renaming two occurrences to one meaning can invalidate an
otherwise legitimate counterexample. -/
theorem alias_control :
    distinguish (· == ·) (.atom false) (.atom true) = some [false] ∧
    distinguish (fun a b : Bool => (a || !a) == (b || !b)) (.atom false) (.atom true) =
      Option.none := by
  decide

end PositiveTest
end Mettapedia.Data
