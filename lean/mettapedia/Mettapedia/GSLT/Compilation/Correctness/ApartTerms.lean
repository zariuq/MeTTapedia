module

public import Mettapedia.GSLT.Compilation.Correctness.SettledTerms
public import Mettapedia.Algebra.Collections.Apartness

/-!
# When two terms differ for every value of their unknown rests

A collection can end in a variable. The variable stands for a rest that is
not known, and a law can reorder, drop or splice a listed member together
with what the rest contains. So the outermost constructors of two such terms
do not decide whether they differ. The test here reads both terms as
collections and compares the patterns that they list
(`Algebra.Collections.Apartness`):

* what is common to two bags or lists is taken away, members as well as
  rests, and what is left decides;
* a set without a rest differs from one that lists a member which differs
  from all members of the first;
* a collection whose operator splices is opened in all its members. A member
  that contains an unknown rest and may itself become a collection of the
  operator, or its unit, counts as one more unknown part.

Outside collections two terms differ if they have different constructors, or
if two of their parts differ, provided that no value of a rest can change the
constructor. Terms without unknown rests are compared as values.

All other variables stand for themselves, as names do.

An inequality holds of two terms if applying the laws makes them settled terms
that differ. A term in which something is left to compute takes part in it
through the terms that display it. A constructor that stands alone is not a
written term, so it is told apart from nothing, also not from the abstraction
that applies it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.Algebra.Collections.Unification (Word)
open Mettapedia.Algebra.Collections.Apartness (setApart bagApart listApart setApart_rel bagApart_rel
  listApart_rel)
open ConstructorNames (collOf? collOf?_eq_some collOf_nil collOf_cons collNilName collConsName)

namespace Unknown

variable {n : Nat}

/-! ### The variables that stand for rests -/

/-- A member of a literal collection that waits for its rest. -/
def waits : Term n → Bool
  | .app (.app (.const c) _) _ => (collOf? collConsName c).isSome
  | _ => false

/-- The term is a variable of this set. -/
def among (W : Fin n → Bool) : Term n → Bool
  | .var i => W i
  | _ => false

/-- A variable of this set occurs in the term. If the mark is set, it has to
occur as the rest behind a member. -/
def occurs (rest : Bool) : {n : Nat} → (Fin n → Bool) → Term n → Bool
  | _, W, .var i => !rest && W i
  | _, _, .const _ | _, _, .head _ => false
  | _, W, .pi a b | _, W, .sigma a b => occurs rest W a || occurs rest (up W) b
  | _, W, .id a x y => occurs rest W a || (occurs rest W x || occurs rest W y)
  | _, W, .lam b => occurs rest (up W) b
  | _, W, .app f x => rest && waits f && among W x || (occurs rest W f || occurs rest W x)
  | _, W, .pair x y => occurs rest W x || occurs rest W y
  | _, W, .fst p | _, W, .snd p | _, W, .refl p => occurs rest W p

/-- The variables that stand for a rest in one of the two terms. -/
def rests (x y : Term n) (i : Fin n) : Bool :=
  occurs true (fun j => decide (j = i)) x || occurs true (fun j => decide (j = i)) y

/-! ### The outermost constructor -/

def top : Term n → Nat
  | .var _ => 0 | .const _ => 1 | .head _ => 2 | .pi _ _ => 3 | .sigma _ _ => 4 | .id _ _ _ => 5
  | .lam _ => 6 | .app _ _ => 7 | .pair _ _ => 8 | .fst _ => 9 | .snd _ => 10 | .refl _ => 11

/-- The parts of the term that no binder encloses, and those below its binder. -/
def below : Term n → List (Term n) × List (Term (n+1))
  | .pi a b | .sigma a b => ([a],[b])
  | .id a x y => ([a,x,y],[])
  | .lam b => ([],[b])
  | .app f x | .pair f x => ([f,x],[])
  | .fst p | .snd p | .refl p => ([p],[])
  | _ => ([],[])

section Laws

variable (L : List CollectionLaw) (W : Fin n → Bool)

/-- At the head of the term is a name, or a constructor without a law that
builds no literal collection. -/
def stiff : Term n → Bool
  | .var i => !W i
  | .const c => (lawAt L c).isNone && !isCell c
  | .app f _ | .fst f | .snd f => stiff f
  | _ => false

/-- No value of the rests changes the outermost constructor or moves a part. -/
def sure : Term n → Bool
  | .var i => !W i
  | .app f _ | .fst f | .snd f => stiff L W f
  | _ => true

/-- The term is a literal collection of this kind, or a collection of this
operator, whose law splices. -/
def reading : Term n → Option (CollType × Option CollectionLaw)
  | .app (.app (.app (.const c) _) _) _ => (collOf? collConsName c).map (·,none)
  | .app (.const c) _ => match collOf? collNilName c with
    | some i => some (i,none)
    | none => ((lawAt L c).filter (·.flatten)).map fun o => (o.kind,some o)
  | _ => none

variable {L} in
/-- The terms that are read as collections. -/
theorem reading_iff {x : Term n} {i : CollType} {o : Option CollectionLaw} :
    reading L x = some (i,o) ↔
      (o = none ∧ ((∃ a u r, x = .app (.app (.app (.const (collConsName i)) a) u) r) ∨
        ∃ a, x = .app (.const (collNilName i)) a)) ∨
      ∃ p s, o = some p ∧ i = p.kind ∧ x = .app (.const p.carrier) s ∧
        lawAt L p.carrier = some p ∧ p.flatten ∧ collOf? collNilName p.carrier = none := by
  constructor
  · intro h
    unfold reading at h
    split at h
    · rename_i c a u r
      obtain ⟨_,found,same⟩ := Option.map_eq_some_iff.mp h
      cases same
      exact .inl ⟨rfl,.inl ⟨a,u,r,by rw [collOf?_eq_some found]⟩⟩
    · rename_i c a
      split at h
      · rename_i j found
        cases h
        exact .inl ⟨rfl,.inr ⟨a,by rw [collOf?_eq_some found]⟩⟩
      · rename_i empty
        obtain ⟨p,found,same⟩ := Option.map_eq_some_iff.mp h
        cases same
        obtain ⟨law,flat⟩ := Option.filter_eq_some_iff.mp found
        obtain ⟨_,rfl⟩ := lawAt_some law
        exact .inr ⟨p,a,rfl,rfl,rfl,law,flat,empty⟩
    · cases h
  · rintro (⟨rfl,⟨a,u,r,rfl⟩ | ⟨a,rfl⟩⟩ | ⟨p,s,rfl,rfl,rfl,law,flat,empty⟩)
    · simp only [reading,collOf_cons,Option.map_some]
    · simp only [reading,collOf_nil]
    · simp [reading,empty,law,flat]

variable {L} in
/-- A collection of an operator is read with its law. -/
theorem reading_law {x : Term n} {i : CollType} {o : CollectionLaw}
    (h : reading L x = some (i,some o)) :
    o ∈ L ∧ o.flatten ∧ i = o.kind := by
  rcases reading_iff.mp h with ⟨bad,_⟩ | ⟨p,_,same,kind,_,law,flat,_⟩
  · cases bad
  · cases same
    exact ⟨(lawAt_some law).1,flat,kind⟩

/-- The value of the term is no collection of an operator and no unit unless
the term is one. -/
def plain (x : Term n) : Bool := !occurs false W x || sure L W x

end Laws

/-! ### The members of a collection -/

section Spread

variable (known : Term n → Bool) (i : CollType) (o : Option CollectionLaw)

/-- A member as it stands. If the operator can splice it for some value of
the rests, its own members are not known. -/
def single (t : Term n) : Term n ⊕ (Bool × Term n) :=
  if o.isNone || known t then .inl t else .inr (false,t)

/-- What a member adds to a collection of the operator, and what a literal
collection of the kind lists if the mark is set. An unknown part carries the
mark with which it is read. -/
def spread : Bool → Term n → Word (Term n) (Bool × Term n)
  | true, .app (.app (.app (.const c) a) x) r =>
    if c = collConsName i then spread false x ++ spread true r
    else [.inr (true,.app (.app (.app (.const c) a) x) r)]
  | true, .app (.const c) a =>
    if c = collNilName i then [] else [.inr (true,.app (.const c) a)]
  | true, t => [.inr (true,t)]
  | false, .app (.const c) s =>
    if o.any fun o => decide (o.carrier = c) then spread true s
    else [single known o (.app (.const c) s)]
  | false, .const c =>
    if o.any fun o => decide (o.unit = some c) then [] else [single known o (.const c)]
  | false, t => [single known o t]

end Spread

section Views

variable (known : Term n → Bool) (i : CollType)

/-- What a chain of members lists: a member and the rest behind it, nothing at
the end, and an unknown part otherwise. -/
theorem spread_chain (o : Option CollectionLaw) (t : Term n) :
    (∃ a u r, t = .app (.app (.app (.const (collConsName i)) a) u) r ∧
      spread known i o true t = spread known i o false u ++ spread known i o true r) ∨
    (∃ a, t = .app (.const (collNilName i)) a ∧ spread known i o true t = []) ∨
    (∀ a u r, t ≠ .app (.app (.app (.const (collConsName i)) a) u) r) ∧
      (∀ a, t ≠ .app (.const (collNilName i)) a) ∧ spread known i o true t = [.inr (true,t)] := by
  by_cases cell : ∃ a u r, t = .app (.app (.app (.const (collConsName i)) a) u) r
  · obtain ⟨a,u,r,rfl⟩ := cell
    exact .inl ⟨a,u,r,rfl,by simp only [spread,ite_true]⟩
  by_cases empty : ∃ a, t = .app (.const (collNilName i)) a
  · obtain ⟨a,rfl⟩ := empty
    exact .inr (.inl ⟨a,rfl,by simp only [spread,ite_true]⟩)
  refine .inr (.inr ⟨fun a u r h => cell ⟨a,u,r,h⟩,fun a h => empty ⟨a,h⟩,?_⟩)
  unfold spread
  split
  · rename_i c a u r _
    rw [ite_eq_right]
    rintro rfl
    exact cell ⟨a,u,r,rfl⟩
  · rename_i c a _
    rw [ite_eq_right]
    rintro rfl
    exact empty ⟨a,rfl⟩
  · rfl
  all_goals simp_all

/-- In a literal collection each member stands as it is. -/
theorem spread_plain (t : Term n) : spread known i none false t = [.inl t] := by
  unfold spread
  split <;> simp_all [single]

/-- What a member adds to a collection of an operator: the members of its own
collection, nothing for the unit, and one part otherwise. -/
theorem spread_member (o : CollectionLaw) (t : Term n) :
    (∃ s, t = .app (.const o.carrier) s ∧
      spread known i (some o) false t = spread known i (some o) true s) ∨
    (∃ u, o.unit = some u ∧ t = .const u ∧ spread known i (some o) false t = []) ∨
    (∀ s, t ≠ .app (.const o.carrier) s) ∧ (∀ u, o.unit = some u → t ≠ .const u) ∧
      spread known i (some o) false t = [if known t then .inl t else .inr (false,t)] := by
  by_cases carrier : ∃ s, t = .app (.const o.carrier) s
  · obtain ⟨s,rfl⟩ := carrier
    exact .inl ⟨s,rfl,by simp [spread]⟩
  by_cases unit : ∃ u, o.unit = some u ∧ t = .const u
  · obtain ⟨u,named,rfl⟩ := unit
    exact .inr (.inl ⟨u,named,rfl,by simp [spread,named]⟩)
  refine .inr (.inr ⟨fun s h => carrier ⟨s,h⟩,fun u named h => unit ⟨u,named,h⟩,?_⟩)
  unfold spread
  split
  · simp_all
  · simp_all
  · simp_all
  · rename_i c s _
    have other : o.carrier ≠ c := by
      rintro rfl
      exact carrier ⟨s,rfl⟩
    simp [other,single]
  · rename_i c _
    have other : o.unit ≠ some c := fun named => unit ⟨c,named,rfl⟩
    simp [other,single]
  · simp [single]

/-- A member that a chain lists is lower than the chain. What a member adds is
no higher than the member. -/
theorem spread_height {o : Option CollectionLaw} (size : Nat) : ∀ {t a : Term n}, sizeOf t < size →
    (.inl a ∈ spread known i o true t → height a < height t) ∧
      (.inl a ∈ spread known i o false t → height a ≤ height t) := by
  induction size with
  | zero => intro _ _ small; omega
  | succ size ih =>
    intro t a small
    constructor
    · intro mem
      rcases spread_chain known i o t with ⟨e,u,r,rfl,form⟩ | ⟨e,rfl,form⟩ | ⟨_,_,form⟩
      · rw [form,List.mem_append] at mem
        simp only [Tm.app.sizeOf_spec] at small
        simp only [height]
        rcases mem with mem | mem
        · have := (ih (by omega)).2 mem
          omega
        · have := (ih (by omega)).1 mem
          omega
      · rw [form] at mem
        cases mem
      · rw [form] at mem
        simp at mem
    · intro mem
      cases o with
      | none =>
        rw [spread_plain] at mem
        obtain rfl : a = t := by simpa using mem
        exact le_rfl
      | some o =>
        rcases spread_member known i o t with ⟨s,rfl,form⟩ | ⟨u,_,rfl,form⟩ | ⟨_,_,form⟩
        · rw [form] at mem
          simp only [Tm.app.sizeOf_spec] at small
          have := (ih (by omega)).1 mem
          simp only [height]
          omega
        · rw [form] at mem
          cases mem
        · rw [form] at mem
          split at mem
          · obtain rfl : a = t := by simpa using mem
            exact le_rfl
          · simp at mem

/-- Each member that is listed for a collection is lower than the collection. -/
theorem reading_height {L : List CollectionLaw} {o : Option CollectionLaw} {t a : Term n}
    (h : reading L t = some (i,o)) (mem : .inl a ∈ spread known i o o.isNone t) :
    height a < height t := by
  cases o with
  | none => exact (spread_height known i _ (Nat.lt_succ_self _)).1 mem
  | some o =>
    rcases reading_iff.mp h with ⟨bad,_⟩ | ⟨_,s,same,_,rfl,_⟩
    · cases bad
    · cases same
      have form : spread known i (some o) false (.app (.const o.carrier) s) =
          spread known i (some o) true s := by simp [spread]
      change .inl a ∈ spread known i (some o) false _ at mem
      rw [form] at mem
      have := (spread_height known i _ (Nat.lt_succ_self _)).1 mem
      simp only [height]
      omega

end Views

/-- Parts of collections with the same value. -/
def alike : Term n ⊕ (Bool × Term n) → Term n ⊕ (Bool × Term n) → Bool
  | .inl x, .inl y => same x y
  | .inr (b,x), .inr (c,y) => b == c && same x y
  | _, _ => false

/-- The test for collections of this kind. -/
def wordsApart {α ι : Type} : CollType → (α ⊕ ι → α ⊕ ι → Bool) → (α → α → Bool) →
    Word α ι → Word α ι → Bool
  | .hashSet, _, apart => setApart apart
  | .hashBag, eq, apart => bagApart eq apart
  | .vec, eq, apart => listApart eq apart

/-! ### The test -/

variable (L : List CollectionLaw)

/-- The two terms differ for all values of the rests in this set, as far as a
search of this depth finds out. -/
def apartAt : Nat → {n : Nat} → (Fin n → Bool) → Term n → Term n → Bool
  | 0, _, W, x, y => !(occurs false W x || occurs false W y) && !same x y
  | k+1, _, W, x, y =>
    if occurs false W x || occurs false W y then
      match (reading L x).or (reading L y) with
      | some (i,o) => wordsApart i alike (apartAt k W)
          (spread (plain L W) i o o.isNone x) (spread (plain L W) i o o.isNone y)
      | none =>
        sure L W x && sure L W y && (top x != top y ||
          (((below x).1.zip (below y).1).any (fun p => apartAt k W p.1 p.2) ||
          ((below x).2.zip (below y).2).any fun p => apartAt k (up W) p.1 p.2))
    else !same x y

/-- The two terms differ for all values of the rests in this set. -/
def apart (W : Fin n → Bool) (x y : Term n) : Bool := apartAt L (height x + height y + 1) W x y

/-! ### The test on corresponding terms -/

section Correspondence

variable {m : Nat} {i : CollType} {o o' : Option CollectionLaw}

theorem wordsApart_rel {α α' ι ι' : Type} {R₁ R₂ : α → α' → Prop} {S₁ S₂ : ι → ι' → Prop}
    {eq : α ⊕ ι → α ⊕ ι → Bool} {eq' : α' ⊕ ι' → α' ⊕ ι' → Bool} {apart : α → α → Bool}
    {apart' : α' → α' → Bool} {xs ys : Word α ι} {xs' ys' : Word α' ι'} {k : CollType}
    (hx : List.Forall₂ (Sum.LiftRel R₁ S₁) xs xs') (hy : List.Forall₂ (Sum.LiftRel R₂ S₂) ys ys')
    (he : ∀ x x' y y', Sum.LiftRel R₁ S₁ x x' → Sum.LiftRel R₂ S₂ y y' → eq x y = eq' x' y')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (found : wordsApart k eq apart xs ys) : wordsApart k eq' apart' xs' ys' := by
  cases k with
  | hashSet => exact setApart_rel hx hy h found
  | hashBag => exact bagApart_rel hx hy he h found
  | vec => exact listApart_rel hx hy he h found

/-- The relation keeps the constructors by which terms are read as
collections, in both directions. -/
structure Corresponds (i : CollType) (o o' : Option CollectionLaw) (R : Term n → Term m → Prop) :
    Prop where
  cell : ∀ {a u r t}, R (.app (.app (.app (.const (collConsName i)) a) u) r) t →
    ∃ a' u' r', t = .app (.app (.app (.const (collConsName i)) a') u') r' ∧ R u u' ∧ R r r'
  cell_only : ∀ {x a u r}, R x (.app (.app (.app (.const (collConsName i)) a) u) r) →
    ∃ a' u' r', x = .app (.app (.app (.const (collConsName i)) a') u') r'
  empty : ∀ {a t}, R (.app (.const (collNilName i)) a) t → ∃ a', t = .app (.const (collNilName i)) a'
  empty_only : ∀ {x a}, R x (.app (.const (collNilName i)) a) →
    ∃ a', x = .app (.const (collNilName i)) a'
  law : o.isSome = o'.isSome
  carrier : ∀ {p p' s t}, o = some p → o' = some p' → R (.app (.const p.carrier) s) t →
    ∃ s', t = .app (.const p'.carrier) s' ∧ R s s'
  carrier_only : ∀ {p p' x s}, o = some p → o' = some p' → R x (.app (.const p'.carrier) s) →
    ∃ s', x = .app (.const p.carrier) s'
  unit : ∀ {p p' u t}, o = some p → o' = some p' → p.unit = some u → R (.const u) t →
    ∃ u', p'.unit = some u' ∧ t = .const u'
  unit_only : ∀ {p p' u x}, o = some p → o' = some p' → p'.unit = some u → R x (.const u) →
    ∃ u', p.unit = some u' ∧ x = .const u'

/-- Corresponding terms list corresponding parts. -/
theorem spread_rel {R : Term n → Term m → Prop} (same : Corresponds i o o' R)
    {known : Term n → Bool} {known' : Term m → Bool} (seen : ∀ {x t}, R x t → known x = known' t)
    (size : Nat) : ∀ {x : Term n} {t : Term m}, sizeOf x < size → R x t → ∀ b,
      List.Forall₂ (Sum.LiftRel R fun p q => p.1 = q.1 ∧ R p.2 q.2) (spread known i o b x)
        (spread known' i o' b t) := by
  induction size with
  | zero => intro _ _ small; omega
  | succ size ih =>
    intro x t small h b
    cases b with
    | true =>
      rcases spread_chain known i o x with ⟨a,u,r,rfl,form⟩ | ⟨a,rfl,form⟩ | ⟨cell,empty,form⟩
      · obtain ⟨a',u',r',rfl,hu,hr⟩ := same.cell h
        simp only [Tm.app.sizeOf_spec] at small
        rw [form,show spread known' i o' true (.app (.app (.app (.const (collConsName i)) a') u') r')
          = spread known' i o' false u' ++ spread known' i o' true r' by
            simp only [spread,ite_true]]
        exact List.rel_append (ih (by omega) hu false) (ih (by omega) hr true)
      · obtain ⟨a',rfl⟩ := same.empty h
        rw [form,show spread known' i o' true (.app (.const (collNilName i)) a') = [] by
          simp only [spread,ite_true]]
        exact .nil
      · rcases spread_chain known' i o' t with ⟨a',u',r',rfl,_⟩ | ⟨a',rfl,_⟩ | ⟨_,_,form'⟩
        · obtain ⟨a,u,r,rfl⟩ := same.cell_only h
          exact absurd rfl (cell a u r)
        · obtain ⟨a,rfl⟩ := same.empty_only h
          exact absurd rfl (empty a)
        · rw [form,form']
          exact .cons (.inr ⟨rfl,h⟩) .nil
    | false =>
      have law := same.law
      match o, o', same with
      | none, none, _ =>
        rw [spread_plain,spread_plain]
        exact .cons (.inl h) .nil
      | some p, some p', same =>
        rcases spread_member known i p x with ⟨s,rfl,form⟩ | ⟨u,named,rfl,form⟩ | ⟨other,unit,form⟩
        · obtain ⟨s',rfl,hs⟩ := same.carrier rfl rfl h
          simp only [Tm.app.sizeOf_spec] at small
          rw [form,show spread known' i (some p') false (.app (.const p'.carrier) s') =
            spread known' i (some p') true s' by simp [spread]]
          exact ih (by omega) hs true
        · obtain ⟨u',named',rfl⟩ := same.unit rfl rfl named h
          rw [form,show spread known' i (some p') false (.const u') = [] by simp [spread,named']]
          exact .nil
        · rcases spread_member known' i p' t with ⟨s',rfl,_⟩ | ⟨u',named',rfl,_⟩ | ⟨_,_,form'⟩
          · obtain ⟨s,rfl⟩ := same.carrier_only rfl rfl h
            exact absurd rfl (other s)
          · obtain ⟨u,named,rfl⟩ := same.unit_only rfl rfl named' h
            exact absurd rfl (unit u named)
          · rw [form,form',seen h]
            split
            · exact .cons (.inl h) .nil
            · exact .cons (.inr ⟨rfl,h⟩) .nil
      | none, some _, _ => cases law
      | some _, none, _ => cases law

end Correspondence

end Unknown

/-! ### The test -/

/-- Each constant in the two terms has all its arguments, and each collection
in them ends or ends in a variable. The laws make them settled terms that
differ for every value of these variables. The Boolean says whether the laws
give each settled term one value. -/
def differUnder (need : DeclName → Nat) (values : Bool) (L : List CollectionLaw) (n : Nat)
    (x y : Term n) : Bool :=
  filled need (fun _ => true) [] x && filled need (fun _ => true) [] y &&
    (values && settled L (applyLaws L x) && settled L (applyLaws L y) &&
      Unknown.apart L (Unknown.rests (applyLaws L x) (applyLaws L y)) (applyLaws L x)
        (applyLaws L y))

/-- The same for the laws that these rules declare. -/
def differFrom (e : Entry) (rs : List GrammarRule) : (n : Nat) → Term n → Term n → Bool :=
  differUnder (needs e) (lawsReadFrom e rs && coherent (lawsFrom e rs)) (lawsFrom e rs)

/-- Both terms can be written in the language, and once the laws are applied
they differ for every value of their unknown rests. -/
def differ (T : Theory) {n : Nat} (x y : Term n) : Bool :=
  differUnder (needs T.entry) (hasValues T) (laws T) n x y

theorem differ_eq (T : Theory) {n : Nat} (x y : Term n) :
    differ T x y = (written T x && written T y &&
      (hasValues T && settled (laws T) (applyLaws (laws T) x) &&
        settled (laws T) (applyLaws (laws T) y) &&
        Unknown.apart (laws T) (Unknown.rests (applyLaws (laws T) x) (applyLaws (laws T) y))
          (applyLaws (laws T) x) (applyLaws (laws T) y))) := rfl

theorem differ_values {T : Theory} {n : Nat} {x y : Term n} (h : differ T x y) : hasValues T := by
  simp only [differ_eq,Bool.and_eq_true] at h
  exact h.2.1.1.1

/-- If all laws are written with the operators, the rules of the language alone
tell the same terms apart. -/
theorem differ_from {T : Theory} (written : lawsWritten T) {n : Nat} (x y : Term n) :
    differ T x y = differFrom T.entry (declared T) n x y := by
  simp only [differ,differFrom,hasValues,written,Bool.and_true,lawsRead,laws]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
