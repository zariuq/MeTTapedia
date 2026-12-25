module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionRelations
public import Mettapedia.TypeTheory.UniverseLevel.Algebra

/-!
# Settled terms and their values

A language can declare that nested collections of an operator are
spliced and that a constant is its unit. A term is settled if nothing
in it is left to compute, also below binders, and no such law applies.
Two settled terms are the same value if they agree up to the order of
the members of a bag, and up to the order and the repetition of the
members of a set, at every depth. A declared equation between two
constructors does not make them the same.

The terms that a language can write have each constructor with all its
arguments, and each literal collection in them ends or ends in a variable.
Such a variable stands for a rest that is not known. A complete term has
none.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (bareKind)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Replacement)
open Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes (Section)
open ConstructorNames
  (collLit unfoldCollLit unfoldCollLit_iff collOf? collNilName collConsName collTag)
open Mettapedia.TypeTheory.UniverseLevel (LevelNF LevelExpr LevelOrder)

/-! ### The laws of a theory -/

/-- The law of an operator on collections: their kind and the type of
their elements, the constant of the operator, whether nested uses are
spliced, and the constant of the unit. -/
structure CollectionLaw where
  kind : CollType
  element : Term 0
  carrier : DeclName
  flatten : Bool
  unit : Option DeclName
  deriving DecidableEq

namespace CollectionLaw

variable (o : CollectionLaw) {n : Nat}

/-- The operator applied to these members. -/
def collection (xs : List (Term n)) : Term n :=
  .app (.const o.carrier) (collLit o.kind (liftClosed o.element) xs)

def neutral : Option (Term n) := o.unit.map .const

def members? : Term n → Option (List (Term n))
  | .app (.const c) m => match unfoldCollLit m with
    | some (k,t,ys) =>
      if c = o.carrier ∧ o.kind = k ∧ liftClosed o.element = t then some ys else none
    | none => none
  | _ => none

variable {o}

theorem members_iff {x : Term n} {ys : List (Term n)} :
    o.members? x = some ys ↔ x = o.collection ys := by
  constructor
  · intro seen
    unfold members? at seen
    split at seen
    · split at seen
      · rename_i one
        split at seen
        · rename_i same
          obtain ⟨rfl,rfl,rfl⟩ := same
          cases seen
          rw [ConstructorNames.unfoldCollLit_eq one]
          rfl
        · cases seen
      · cases seen
    · cases seen
  · rintro rfl
    have whole : unfoldCollLit (collLit o.kind (liftClosed o.element : Term n) ys) =
        some (o.kind,liftClosed o.element,ys) := unfoldCollLit_iff.mpr rfl
    simp only [members?,collection,whole,and_self,ite_true]

theorem members_neutral {x : Term n} (h : o.neutral = some x) : o.members? x = none := by
  obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end CollectionLaw

section Declarations

variable (e : Entry) (rs : List GrammarRule)

/-- The constant of a constructor that takes this number of fields. -/
def head (fields : Nat) (f : String) : Option DeclName :=
  (constructor e f).bind fun i => if i.before.arity = fields then some i.name else none

def unitOf (sort : String) : Option String → Option (Option DeclName)
  | none => some none
  | some u =>
    if rs.any fun c => c.label == u && c.category == sort && c.params.isEmpty then
      (head e 0 u).map some else none

/-- The law that one of the grammar rules declares for its operator. -/
def lawOf (r : GrammarRule) : Option CollectionLaw :=
  match r.algebra?, r.bareParams with
  | some law, [.simple _ (.collection k (.base a))] =>
    if r.category == a then
      match types e a, head e 1 r.label, unitOf e rs a law.unit with
      | some element, some carrier, some unit => some ⟨k,element,carrier,law.flatten,unit⟩
      | _, _, _ => none
    else none
  | _, _ => none

/-- The operator, the element sort and the unit of each declared law
are constants. -/
def lawsReadFrom : Bool := rs.all fun r => r.algebra?.isNone || (lawOf e rs r).isSome

def lawsFrom : List CollectionLaw := rs.filterMap (lawOf e rs)

end Declarations

def lawsRead (T : Theory) : Bool := lawsReadFrom T.entry (declared T)

def laws (T : Theory) : List CollectionLaw := lawsFrom T.entry (declared T)

/-! ### Constants with all their arguments, collections with all their members -/

/-- The number of arguments that a type asks for. -/
def arguments : {n : Nat} → Term n → Nat
  | _, .pi _ b => arguments b + 1
  | _, _ => 0

/-- The number of arguments that a constant needs by its declared type. -/
def needs (e : Entry) (c : DeclName) : Nat := (((rules e).constantType c).map arguments).getD 0

/-- One argument is given. -/
def supplied : Option Nat → Option Nat
  | some (k+1) => some k
  | _ => none

/-- A set of variables, below one more binder. -/
def up {n : Nat} (W : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases false W

/-- The number of arguments that are missing until the term is an empty
collection, a member in front of a rest, or a variable of this set. -/
def missing : {n : Nat} → (Fin n → Bool) → Term n → Option Nat
  | _, W, .var i => if W i then some 0 else none
  | _, _, .const c =>
    if (collOf? collNilName c).isSome then some 1
    else if (collOf? collConsName c).isSome then some 3 else none
  | _, W, .app f _ => supplied (missing W f)
  | _, _, _ => none

/-- The third of these is marked. -/
def third : List Bool → Bool
  | _ :: _ :: b :: _ => b
  | _ => false

/-- Each constant in the term has the arguments that it needs, and the rest
behind a member is again a collection or a variable of this set. The list has
one entry for each further argument of the term itself and tells whether it is
a collection. -/
def filled (need : DeclName → Nat) : {n : Nat} → (Fin n → Bool) → List Bool → Term n → Bool
  | _, _, _, .var _ | _, _, _, .head _ => true
  | _, _, k, .const c =>
    decide (need c ≤ k.length) && ((collOf? collConsName c).isNone || third k)
  | _, W, k, .app f x =>
    filled need W (decide (missing W x = some 0) :: k) f && filled need W [] x
  | _, W, _, .pi a b | _, W, _, .sigma a b => filled need W [] a && filled need (up W) [] b
  | _, W, _, .pair a b => filled need W [] a && filled need W [] b
  | _, W, _, .id a x y => filled need W [] a && filled need W [] x && filled need W [] y
  | _, W, _, .lam b => filled need (up W) [] b
  | _, W, _, .refl b | _, W, _, .fst b | _, W, _, .snd b => filled need W [] b

/-- Each constant in the term has all its arguments, and each collection in
it lists all its members. -/
def complete (T : Theory) {n : Nat} (x : Term n) : Bool :=
  filled (needs T.entry) (fun _ => false) [] x

/-- Each constant in the term has all its arguments, and each collection in
it ends or ends in a variable. -/
def written (T : Theory) {n : Nat} (x : Term n) : Bool :=
  filled (needs T.entry) (fun _ => true) [] x

/-! ### Equal values -/

/-- The level of a universe, in normal form. -/
def level : Tower.Head → Option (LevelNF Nat)
  | .legacyGround => none
  | .sort l => some (.normalize l)

theorem level_iff (u v : Tower.Head) : level u = level v ↔ Tower.rules.headEq u v := by
  cases u <;> cases v <;>
    simp only [level,Option.some.injEq,reduceCtorEq,LevelNF.normalize_eq_iff] <;> rfl

section Levels

variable {K : Type}

/-- The level raised this many times. -/
def raised (e : LevelExpr K) : Nat → LevelExpr K
  | 0 => e
  | k+1 => .succ (raised e k)

/-- An expression for a level in normal form. -/
def levelExpr (l : LevelNF K) : LevelExpr K :=
  l.params.foldl (fun e p => .max e (raised (.param p.1) p.2)) (.const l.constPart)

variable [LevelOrder K] (v : Nat → K)

theorem eval_raised (e : LevelExpr K) (k : Nat) :
    (raised e k).eval v = LevelOrder.addNat (e.eval v) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg LevelOrder.succ ih

theorem eval_levelExpr (l : LevelNF K) : (levelExpr l).eval v = l.eval v := by
  obtain ⟨c,ps⟩ := l
  have go (e : LevelExpr K) :
      (ps.foldl (fun e p => .max e (raised (.param p.1) p.2)) e).eval v =
        ps.foldl (fun r (p : Nat × Nat) => max r (LevelOrder.addNat (v p.1) p.2)) (e.eval v) := by
    induction ps generalizing e with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      simp only [LevelExpr.eval,eval_raised]
  exact go (.const c)

end Levels

/-- One universe for each level. -/
def leveled : Tower.Head → Tower.Head
  | .legacyGround => .legacyGround
  | .sort l => .sort (levelExpr (.normalize l))

theorem level_leveled (u : Tower.Head) : level (leveled u) = level u := by
  cases u with
  | legacyGround => rfl
  | sort l => exact congrArg some ((LevelNF.normalize_eq_iff _ _).mpr fun v =>
      (eval_levelExpr v _).trans (LevelNF.eval_normalize v l))

theorem leveled_iff (u v : Tower.Head) : leveled u = leveled v ↔ level u = level v := by
  refine ⟨fun h => (level_leveled u).symm.trans ((congrArg level h).trans (level_leveled v)),
    fun h => ?_⟩
  cases u <;> cases v <;> simp only [level,Option.some.injEq,reduceCtorEq] at h
  · rfl
  · exact congrArg (fun l => (LevelTower.Head.sort (levelExpr l) : Tower.Head)) h

def height : {n : Nat} → Term n → Nat
  | _, .var _ | _, .const _ | _, .head _ => 0
  | _, .pi a b | _, .sigma a b | _, .app a b | _, .pair a b => max (height a) (height b) + 1
  | _, .id a x y => max (height a) (max (height x) (height y)) + 1
  | _, .lam b | _, .fst b | _, .snd b | _, .refl b => height b + 1

/-- Take from the second list one partner for each member of the first. -/
def matched {α β : Type} (eq : α → β → Bool) : List α → List β → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => ys.any (eq x) && matched eq xs (ys.eraseP (eq x))

def sameMembers {α β : Type} (eq : α → β → Bool) : CollType → List α → List β → Bool
  | .hashBag, xs, ys => matched eq xs ys
  | .hashSet, xs, ys => xs.all (fun x => ys.any (eq x)) && ys.all fun y => xs.any fun x => eq x y
  | .vec, xs, ys => xs.length == ys.length && (xs.zip ys).all fun p => eq p.1 p.2

def sameAt : Nat → {n : Nat} → Term n → Term n → Bool
  | 0, _, _, _ => false
  | k+1, _, x, y =>
    match unfoldCollLit x, unfoldCollLit y with
    | some (i,a,xs), some (j,b,ys) =>
      i == j && sameAt k a b && sameMembers (fun x y => sameAt k x y) i xs ys
    | none, none => match x, y with
      | .var i, .var j => i == j
      | .const c, .const d => c == d
      | .head u, .head v => level u == level v
      | .pi a b, .pi c d => sameAt k a c && sameAt k b d
      | .sigma a b, .sigma c d => sameAt k a c && sameAt k b d
      | .id a x y, .id b u v => sameAt k a b && sameAt k x u && sameAt k y v
      | .lam a, .lam b => sameAt k a b
      | .app a b, .app c d => sameAt k a c && sameAt k b d
      | .pair a b, .pair c d => sameAt k a c && sameAt k b d
      | .fst a, .fst b => sameAt k a b
      | .snd a, .snd b => sameAt k a b
      | .refl a, .refl b => sameAt k a b
      | _, _ => false
    | _, _ => false

/-- The terms are equal up to the order of the members of a bag, and up
to the order and the repetition of the members of a set. -/
def same {n : Nat} (x y : Term n) : Bool := sameAt (height x + 1) x y

/-- Members of this kind are all one. -/
def alone {n : Nat} : CollType → List (Term n) → Bool
  | .hashSet, x :: xs => xs.all (same x)
  | _, [_] => true
  | _, _ => false

/-! ### Applying the laws -/

namespace CollectionLaw

variable (o : CollectionLaw) {n : Nat}

/-- One level of nesting. -/
def expose (x : Term n) : List (Term n) :=
  if o.flatten then (o.members? x).getD [x] else [x]

/-- One use of the law on the members. -/
def core (xs : List (Term n)) : List (Term n) :=
  (xs.flatMap o.expose).filter fun x => o.neutral != some x

/-- What one use of the law makes of a collection of these members. -/
def reduct (xs : List (Term n)) : Term n :=
  match o.core xs with
  | [] => o.neutral.getD (o.collection [])
  | x :: ys => if o.flatten && alone o.kind (x :: ys) then x else o.collection (x :: ys)

end CollectionLaw

section Laws

variable (L : List CollectionLaw)

def lawAt (c : DeclName) : Option CollectionLaw := L.find? fun o => decide (o.carrier = c)

/-- An application, after one use of the law if the function is an operator
with a law and the argument is a literal collection. -/
def useLaw {n : Nat} : Term n → Term n → Term n
  | .const c, x => match lawAt L c with
    | some o => ((o.members? (.app (.const c) x)).map o.reduct).getD (.app (.const c) x)
    | none => .app (.const c) x
  | f, x => .app f x

/-- The laws applied in all parts of the term, from the inside outwards. -/
def applyLaws : {n : Nat} → Term n → Term n
  | _, .var i => .var i
  | _, .const c => .const c
  | _, .head u => .head (leveled u)
  | _, .pi a b => .pi (applyLaws a) (applyLaws b)
  | _, .sigma a b => .sigma (applyLaws a) (applyLaws b)
  | _, .id a x y => .id (applyLaws a) (applyLaws x) (applyLaws y)
  | _, .lam b => .lam (applyLaws b)
  | _, .app f x => useLaw L (applyLaws f) (applyLaws x)
  | _, .pair x y => .pair (applyLaws x) (applyLaws y)
  | _, .fst p => .fst (applyLaws p)
  | _, .snd p => .snd (applyLaws p)
  | _, .refl x => .refl (applyLaws x)

variable {L}

theorem lawAt_some {c : DeclName} {o : CollectionLaw} (h : lawAt L c = some o) :
    o ∈ L ∧ o.carrier = c := by
  unfold lawAt at h
  exact ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

theorem useLaw_collection {n : Nat} {o : CollectionLaw} (found : lawAt L o.carrier = some o)
    (xs : List (Term n)) :
    useLaw L (.const o.carrier) (collLit o.kind (liftClosed o.element) xs) = o.reduct xs := by
  have members : o.members? (.app (.const o.carrier) (collLit o.kind (liftClosed o.element) xs)) =
      some xs := CollectionLaw.members_iff.mpr rfl
  simp only [useLaw,found,members,Option.map_some,Option.getD_some]

/-- Either nothing happens, or an operator with a law meets its members. -/
theorem useLaw_cases {n : Nat} (f x : Term n) :
    (useLaw L f x = .app f x ∧ ∀ o xs, lawAt L o.carrier = some o → f = .const o.carrier →
      x ≠ collLit o.kind (liftClosed o.element) xs) ∨
    ∃ o xs, lawAt L o.carrier = some o ∧ f = .const o.carrier ∧
      x = collLit o.kind (liftClosed o.element) xs ∧ useLaw L f x = o.reduct xs := by
  by_cases h : ∃ o xs, lawAt L o.carrier = some o ∧ f = .const o.carrier ∧
      x = collLit o.kind (liftClosed o.element) xs
  · obtain ⟨o,xs,found,rfl,rfl⟩ := h
    exact .inr ⟨o,xs,found,rfl,rfl,useLaw_collection found xs⟩
  · refine .inl ⟨?_,fun o xs found one two => h ⟨o,xs,found,one,two⟩⟩
    unfold useLaw
    split
    · rename_i c x
      split
      · rename_i o found
        obtain ⟨_,rfl⟩ := lawAt_some found
        cases seen : o.members? (.app (.const o.carrier) x) with
        | none => rfl
        | some xs =>
          exact absurd ⟨o,xs,found,rfl,(Tm.app.inj (CollectionLaw.members_iff.mp seen)).2⟩ h
      · rfl
    · rfl

end Laws

/-! ### Settled terms -/

section Settled

variable (L : List CollectionLaw)

def unitIn (c : DeclName) : Bool := L.any fun o => decide (o.unit = some c)

/-- The constants from which literal collections are built. -/
def isCell (c : DeclName) : Bool :=
  (collOf? collNilName c).isSome || (collOf? collConsName c).isSome

@[simp] theorem isCell_nil (k : CollType) : isCell (collNilName k) = true := by simp [isCell]
@[simp] theorem isCell_cons (k : CollType) : isCell (collConsName k) = true := by simp [isCell]

@[simp] theorem cons_of_nil (k : CollType) : collOf? collConsName (collNilName k) = none := by
  cases k <;> simp [collOf?,collConsName,collNilName,collTag]

@[simp] theorem nil_of_cons (k : CollType) : collOf? collNilName (collConsName k) = none := by
  cases k <;> simp [collOf?,collConsName,collNilName,collTag]

/-- No law mentions the constant. -/
def ordinary (c : DeclName) : Bool := (lawAt L c).isNone && !unitIn L c

/-- Each operator has one law, no unit is an operator, and the elements
have a constant sort. -/
def coherent : Bool := L.all fun o =>
  decide (lawAt L o.carrier = some o) && !unitIn L o.carrier && !isCell o.carrier &&
  o.unit.all (fun u => !isCell u) &&
  match o.element with
  | .const a => ordinary L a && !isCell a
  | _ => false

variable {n : Nat}

/-- A variable or an ordinary constructor with any fields and
projections. Nothing computes when it is applied. -/
def rigid : {n : Nat} → Term n → Bool
  | _, .var _ => true
  | _, .const c => ordinary L c
  | _, .app f _ | _, .fst f | _, .snd f => rigid f
  | _, _ => false

/-- A collection that ends in an unknown rest. -/
def openTail (k : CollType) (a : Term n) : Term n → Bool
  | .app (.app (.app (.const c) b) x) r => match collOf? collConsName c with
    | some j => j == k && decide (b = a) && openTail k a r
    | none => rigid L (.app (.app (.app (.const c) b) x) r)
  | .app (.const c) b => (collOf? collNilName c).isNone && rigid L (.app (.const c) b)
  | r => rigid L r

/-- The law changes nothing in a collection of these members. -/
def CollectionLaw.steady (o : CollectionLaw) (xs : List (Term n)) : Bool :=
  (xs.all fun x => o.neutral != some x && !(o.flatten && (o.members? x).isSome)) &&
  !(xs.isEmpty && o.unit.isSome) && !(o.flatten && alone o.kind xs)

/-- The rest of a collection of this kind and element type. -/
def restOf (k : CollType) (a r : Term n) : Bool :=
  match unfoldCollLit r with
  | some (j,b,_) => j == k && decide (b = a)
  | none => openTail L k a r

/-- Nothing computes when the first term is applied to the second. -/
def inert : Term n → Term n → Bool
  | .const c, x => match lawAt L c with
    | some o => match unfoldCollLit x with
      | some (j,b,xs) => j == o.kind && decide (b = liftClosed o.element) && o.steady xs
      | none => openTail L o.kind (liftClosed o.element) x
    | none => !unitIn L c
  | .app (.app (.const c) a) y, x => match collOf? collConsName c with
    | some k => restOf L k a x
    | none => rigid L (.app (.app (.const c) a) y)
  | f, _ => rigid L f

/-- Nothing is left to compute, at any depth, and no law applies. -/
def settled : {n : Nat} → Term n → Bool
  | _, .var _ | _, .const _ | _, .head _ => true
  | _, .pi a b | _, .sigma a b | _, .pair a b => settled a && settled b
  | _, .id a x y => settled a && settled x && settled y
  | _, .lam b | _, .refl b => settled b
  | _, .fst p | _, .snd p => rigid L p && settled p
  | _, .app f x => settled f && settled x && inert L f x

end Settled

/-- An operator on collections that states no law replaces only an operator on
collections that states none. The laws of any other operator, or what its
equations say of it, would be lost without a word. -/
def statesLaws : List GrammarRule → List Replacement → Bool
  | _, [] => true
  | rs, row :: rows =>
    ((bareKind row.rule).isNone || row.rule.algebra?.isSome || rs.all fun r =>
      r.label != row.old || (bareKind r).isSome && r.algebra?.isNone) &&
    statesLaws (replaced rs row) rows

/-- This holds of all replacements in the sections, read in their order. -/
def lawsStated : List GrammarRule → List Section → Bool
  | _, [] => true
  | rs, part :: parts =>
    (match part with | .objects (.replacements rows) => statesLaws rs rows | _ => true) &&
    lawsStated (constructorsAfter rs part) parts

/-- The laws of all operators on collections are written with the operators
that the language has in the end. -/
def lawsWritten (T : Theory) : Bool := lawsStated [] T.source.parts

/-- All laws are read, and they give each settled term one value. -/
def hasValues (T : Theory) : Bool := lawsRead T && coherent (laws T) && lawsWritten T

theorem hasValues.parts {T : Theory} (values : hasValues T) : lawsRead T ∧ coherent (laws T) :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp values).1

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
