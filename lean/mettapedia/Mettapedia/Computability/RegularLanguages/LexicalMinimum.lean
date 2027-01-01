module

public import Mettapedia.Computability.RegularLanguages.LexicalMorphism
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Prod

/-!
# The minimum observable alphabet of a marked partial recognizer

The observer sees a missing transition or a present row with its full
ordered list of accepting definitions. In particular a present row
without marks differs from the missing row. A static letter encoding
can merge two letters precisely when no prefix and continuation
distinguish them. Counting only attained codes avoids charging for
unused columns of a table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical.Recognizer.Observation

universe u v
variable {α : Type u} {γ : Type v} (R : Recognizer α)

def output (s : R.State) : Option (List ℕ) :=
  s.map fun q => R.indices (some q)

def residual (s : R.State) (right : List α) := output R (R.run s right)

def observe := residual R R.initial

def profile (a : α) (left right : List α) := observe R (left ++ a :: right)

abbrev Column := Set.range (profile R)

def column (a : α) : Column R := ⟨profile R a,a,rfl⟩

def Reachable (s : R.State) := ∃ left, R.run R.initial left = s

theorem column_eq_iff (a b : α) :
    column R a = column R b ↔
      ∀ s, Reachable R s → residual R (R.advance s a) = residual R (R.advance s b) := by
  constructor
  · intro eq s reached
    obtain ⟨left,rfl⟩ := reached
    have same : profile R a = profile R b := congrArg Subtype.val eq
    funext right
    simpa only [profile,observe,residual,run_append,run_cons] using congrFun (congrFun same left) right
  · intro agree
    apply Subtype.ext
    change profile R a = profile R b
    funext left right
    simp only [profile,observe,residual,run_append,run_cons]
    exact congrFun (agree _ ⟨left,rfl⟩) right

theorem separated_iff (a b : α) :
    column R a ≠ column R b ↔ ∃ left right,
      observe R (left ++ a :: right) ≠ observe R (left ++ b :: right) := by
  constructor
  · intro ne
    by_contra! same
    exact ne (Subtype.ext (show profile R a = profile R b from funext fun l => funext (same l)))
  · rintro ⟨left,right,different⟩ eq
    exact different (congrFun (congrFun (show profile R a = profile R b from
      congrArg Subtype.val eq) left) right)

theorem column_onto : Function.Surjective (column R) := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩

/-- Preservation allows any evaluator of the encoded word. -/
def Preserves (code : α → γ) :=
  ∀ xs ys, xs.map code = ys.map code → observe R xs = observe R ys

theorem evaluator_iff (code : α → γ) :
    (∃ read : List γ → Option (List ℕ), ∀ xs, read (xs.map code) = observe R xs) ↔
      Preserves R code := by
  constructor
  · rintro ⟨read,faithful⟩ xs ys eq
    rw [← faithful,← faithful,eq]
  · classical
    intro same
    let read := fun ys => if h : ∃ xs, List.map code xs = ys then
      observe R (Classical.choose h) else none
    refine ⟨read,fun xs => ?_⟩
    have has : ∃ pre, List.map code pre = xs.map code := ⟨xs,rfl⟩
    unfold read
    rw [dite_eq_left has]
    exact same _ _ (Classical.choose_spec has)

theorem preserves_iff (code : α → γ) :
    Preserves R code ↔ ∀ a b, code a = code b → column R a = column R b := by
  constructor
  · intro faithful a b same
    apply Subtype.ext
    change profile R a = profile R b
    funext l r
    exact faithful _ _ (by simp [same])
  · intro respects
    have replace (xs ys left : List α) (eq : xs.map code = ys.map code) :
        observe R (left ++ xs) = observe R (left ++ ys) := by
      induction xs generalizing ys left with
      | nil =>
        have empty : ys = [] := by simpa using eq.symm
        rw [empty]
      | cons a xs ih =>
        cases ys with
        | nil => simp at eq
        | cons b ys =>
          obtain ⟨head,tail⟩ := List.cons.inj eq
          have same : profile R a = profile R b := congrArg Subtype.val (respects _ _ head)
          refine (congrFun (congrFun same left) xs).trans ?_
          simpa [profile] using ih ys (left ++ [b]) tail
    exact fun xs ys eq => replace xs ys [] eq

theorem attained : Preserves R (column R) :=
  (preserves_iff _ _).mpr fun _ _ h => h

section
variable {R : Recognizer α} {code : α → γ}

theorem Preserves.factor (faithful : Preserves R code) :
    ∃ f : Set.range code → Column R, Function.Surjective f ∧
      ∀ a, f ⟨code a,a,rfl⟩ = column R a := by
  let f (z : Set.range code) := column R (Classical.choose z.property)
  have commute (a : α) : f ⟨code a,a,rfl⟩ = column R a :=
    (preserves_iff _ _).mp faithful _ a
      (Classical.choose_spec (show ∃ x, code x = code a from ⟨a,rfl⟩))
  refine ⟨f,?_,commute⟩
  intro c
  obtain ⟨a,rfl⟩ := column_onto R c
  exact ⟨_,commute a⟩

theorem Preserves.minimum [Finite (Set.range code)] (faithful : Preserves R code) :
    Nat.card (Column R) ≤ Nat.card (Set.range code) := by
  obtain ⟨f,surj,_⟩ := faithful.factor
  exact Nat.card_le_card_of_surjective f surj

/-- Any finite family with pairwise distinguishing contexts gives an
independent lower bound, even without enumerating the quotient. -/
theorem Preserves.packing [Finite (Set.range code)] (faithful : Preserves R code)
    {n : ℕ} (letters : Fin n → α)
    (apart : ∀ i j, i ≠ j → ∃ l r,
      observe R (l ++ letters i :: r) ≠ observe R (l ++ letters j :: r)) :
    n ≤ Nat.card (Set.range code) := by
  let f := fun i => (⟨code (letters i),letters i,rfl⟩ : Set.range code)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra h
    exact ((separated_iff _ _ _).mpr (apart i j h))
      ((preserves_iff _ _).mp faithful _ _ (congrArg Subtype.val eq))
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at le
  exact le

end

theorem column_card : Nat.card (Set.range (column R)) = Nat.card (Column R) := by
  apply Nat.card_congr
  exact Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun c => ⟨⟨c,column_onto R c⟩,rfl⟩⟩

theorem machine_preserves (S : Recognizer α) (same : ∀ xs, observe R xs = observe S xs) :
    Preserves R S.machine.classOf := by
  apply (preserves_iff _ _).mpr
  intro a b eq
  apply Subtype.ext
  change profile R a = profile R b
  funext l r
  rw [profile,profile,same,same]
  simp only [observe,residual,run_append,run_cons,advance,eq]

theorem machine_minimum (S : Recognizer α) [Finite (Set.range S.machine.classOf)]
    (same : ∀ xs, observe R xs = observe S xs) :
    Nat.card (Column R) ≤ Nat.card (Set.range S.machine.classOf) :=
  (machine_preserves R S same).minimum

/-!
## Simultaneous quotient of reachable rows and letters

The target has one state per distinct reachable present residual.
Unreachable rows need not respect the minimum column partition.
The restriction maps to both the original and the quotient by
morphisms of marked partial automata.
-/

abbrev Source := {q : R.machine.State // Reachable R (some q)}

def pack (s : R.State) (reachable : Reachable R s) : Option (Source R) :=
  match s,reachable with
  | none,_ => none
  | some q,h => some ⟨q,h⟩

def root : Source R := ⟨R.machine.start,[],rfl⟩

theorem reach_step {s : R.State} (h : Reachable R s) (a : α) : Reachable R (R.advance s a) := by
  obtain ⟨l,rfl⟩ := h
  exact ⟨l ++ [a],R.run_snoc _ _ _⟩

def next (q : Source R) (a : α) :=
  pack R (R.advance (some q.val) a) (reach_step R q.property a)

def restrict : Recognizer α where
  machine := {
    State := Source R
    Class := α
    classOf := id
    start := root R
    step := next R
    first q := R.machine.first q.val }
  count := R.count
  marked q i := R.marked q.val i

theorem forget_pack (s : R.State) (h : Reachable R s) :
    (pack R s h).map Subtype.val = s := by cases s <;> rfl

def inclusion : Morphism (restrict R) R where
  state := fun q => q.val
  start := rfl
  step q a := forget_pack R _ (reach_step R q.property a)
  output _ := rfl

def future (q : Source R) := residual R (some q.val)

abbrev Row := Set.range (future R)

def row (q : Source R) : Row R := ⟨future R q,q,rfl⟩

theorem row_eq_iff (p q : Source R) :
    row R p = row R q ↔ future R p = future R q :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

theorem pack_congr {s t : R.State} {hs : Reachable R s} {ht : Reachable R t}
    (eq : residual R s = residual R t) :
    (pack R s hs).map (row R) = (pack R t ht).map (row R) := by
  have now := congrFun eq []
  cases s <;> cases t
  · rfl
  · simp [residual,output] at now
  · simp [residual,output] at now
  · exact congrArg some (Subtype.ext eq)

theorem next_congr {p q : Source R} {a b : α} (e : row R p = row R q)
    (c : column R a = column R b) :
    (next R p a).map (row R) = (next R q b).map (row R) := by
  apply pack_congr
  refine Eq.trans ?_ ((column_eq_iff R a b).mp c _ q.property)
  funext xs
  exact congrFun ((row_eq_iff R p q).mp e) (a :: xs)

noncomputable def source (q : Row R) : Source R := Classical.choose q.property
noncomputable def letter (c : Column R) : α := Classical.choose c.property

theorem source_eq (q : Row R) : row R (source R q) = q :=
  Subtype.ext (Classical.choose_spec q.property)

theorem letter_eq (c : Column R) : column R (letter R c) = c :=
  Subtype.ext (Classical.choose_spec c.property)

/-- Representatives are a convenience. The transition and full mark
list at each quotient row are independent of their choice. -/
noncomputable def minimize : Recognizer α where
  machine := {
    State := Row R
    Class := Column R
    classOf := column R
    start := row R (root R)
    step q c := (next R (source R q) (letter R c)).map (row R)
    first q := (q.val []).bind List.head? }
  count := R.count
  marked q i := R.marked (source R q).val i

noncomputable def projection : Morphism (restrict R) (minimize R) where
  state := row R
  start := rfl
  step q a := next_congr R (source_eq R (row R q)).symm (letter_eq R (column R a)).symm
  output q := by
    change Source R at q
    change R.indices (some q.val) = R.indices (some (source R (row R q)).val)
    have same := congrFun ((row_eq_iff R _ _).mp (source_eq R (row R q)).symm) []
    exact Option.some.inj same

private theorem along {R S : Recognizer α} (f : Morphism R S) (xs : List α) :
    observe R xs = observe S xs := by
  unfold observe residual
  rw [← f.initial,← f.run]
  cases R.run R.initial xs with
  | none => rfl
  | some q => exact congrArg some (f.output q)

theorem minimize_observe (xs : List α) : observe (minimize R) xs = observe R xs :=
  (along (projection R) xs).symm.trans (along (inclusion R) xs)

theorem minimize_recognizes (rules : List (LexerRule α)) :
    (minimize R).Recognizes rules ↔ R.Recognizes rules :=
  ((projection R).correct rules).trans ((inclusion R).correct rules).symm

theorem minimize_reports {β : Type*} [DecidableEq γ] (key : β → γ)
    (decode : LexerMatch → List β) (xs : List α) :
    (minimize R).report key decode xs = R.report key decode xs :=
  ((projection R).report key decode xs).trans ((inclusion R).report key decode xs).symm

theorem minimize_paths [DecidableEq γ] (kind : ℕ → γ) (fuel p : ℕ) (xs : List α) :
    (minimize R).paths kind fuel p xs = R.paths kind fuel p xs :=
  ((projection R).paths kind fuel p xs).trans ((inclusion R).paths kind fuel p xs).symm

/-- No implementation of the same observer can use fewer attained
input classes, regardless of its choice of states or transitions. -/
theorem optimal (S : Recognizer α) [Finite (Set.range S.machine.classOf)]
    (same : ∀ xs, observe R xs = observe S xs) :
    Nat.card (Set.range (minimize R).machine.classOf) ≤ Nat.card (Set.range S.machine.classOf) := by
  change Nat.card (Set.range (column R)) ≤ _
  rw [column_card]
  exact machine_minimum R S same

/-!
## Short distinguishing contexts

A shortest access word does not repeat a state. A shortest separating
continuation does not repeat a pair of states. The bounds include the
absorbing missing state and allow an empty prefix or continuation.
-/

private theorem shorten {X : Type*} [Fintype X] (go : X → List α → X)
    (append : ∀ s xs ys, go s (xs ++ ys) = go (go s xs) ys)
    (start : X) (word : List α) :
    ∃ ys, ys.length < Fintype.card X ∧ go start ys = go start word := by
  classical
  have bound : ∃ n, ∃ ys, ys.length = n ∧ go start ys = go start word :=
    ⟨_,word,rfl,rfl⟩
  obtain ⟨ys,len,hit⟩ := Nat.find_spec bound
  let path : Fin (ys.length+1) → X := fun i => go start (ys.take i.val)
  have different (i j : Fin (ys.length+1)) (lt : i.val < j.val) (eq : path i = path j) : False := by
    have shorter : (ys.take i.val ++ ys.drop j.val).length < Nat.find bound := by
      simp only [List.length_take,List.length_drop,List.length_append]
      omega
    apply Nat.find_min bound shorter
    refine ⟨_,rfl,?_⟩
    change go start (ys.take i.val) = go start (ys.take j.val) at eq
    rw [append,eq,← append,List.take_append_drop,hit]
  have injective : Function.Injective path := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (different i j h eq).elim
    · exact Fin.ext h
    · exact (different j i h eq.symm).elim
  have le := Fintype.card_le_of_injective path injective
  rw [Fintype.card_fin] at le
  exact ⟨ys,le,hit⟩

theorem short_separation [Fintype R.State] (a b : α) :
    column R a ≠ column R b ↔
      ∃ l r : List α, l.length < Fintype.card R.State ∧
        r.length < Fintype.card R.State * Fintype.card R.State ∧
        observe R (l ++ a :: r) ≠ observe R (l ++ b :: r) := by
  rw [separated_iff]
  constructor
  · rintro ⟨left,right,apart⟩
    let pair := fun (q : R.State × R.State) xs => (R.run q.1 xs,R.run q.2 xs)
    have append : ∀ s xs ys, pair s (xs ++ ys) = pair (pair s xs) ys := by
      simp [pair,run_append]
    let q := R.run R.initial left
    obtain ⟨l,hl,e⟩ := shorten R.run R.run_append R.initial left
    obtain ⟨r,hr,eq⟩ :=
      shorten pair append (R.advance q a,R.advance q b) right
    rw [Fintype.card_prod] at hr
    refine ⟨l,r,hl,hr,?_⟩
    have ha := congrArg Prod.fst eq
    have hb := congrArg Prod.snd eq
    dsimp only [pair,q] at ha hb
    simp only [observe,residual,run_append,run_cons,e,ha,hb] at apart ⊢
    exact apart
  · rintro ⟨l,r,_,_,apart⟩
    exact ⟨l,r,apart⟩

/-!
## Separating observations

Every nonempty word has mark 0. Only one final letter adds mark 1.
A scanner reporting only the first mark can use one
column. Full ordered observation requires both. The remaining examples
distinguish missing from present but unmarked, and show that the
separating context may need letters on both sides.
-/

namespace Controls

def twins : Recognizer Bool where
  machine := ⟨Option Bool,Bool,id,none,fun _ a => some (some a),fun q => q.map (fun _ => 0)⟩
  count := 2
  marked q i := q.isSome && (i == 0 || (q == some true && i == 1))

def one (_ : Bool) : Bool := false

theorem one_column : Nat.card (Set.range one) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨false,false,rfl⟩,?_⟩
  rintro ⟨_,a,rfl⟩
  rfl

theorem first_only (xs : List Bool) :
    (observe twins xs).map List.head? = if xs.isEmpty then some none else some (some 0) := by
  have positive (tail : List Bool) (a : Bool) (q : Option Bool) :
      (residual twins (some q) (a :: tail)).map List.head? = some (some 0) := by
    induction tail generalizing a q with
    | nil => cases a <;> rfl
    | cons b tail ih => exact ih b (some a)
  cases xs with
  | nil => rfl
  | cons a xs => exact positive xs a none

theorem first_factor :
    ∃ read : List Bool → Option (Option ℕ), ∀ xs, read (xs.map one) =
      (observe twins xs).map List.head? := by
  refine ⟨fun ys => if ys.isEmpty then some none else some (some 0),fun xs => ?_⟩
  simp [first_only]

theorem missed_mark : ¬ Preserves twins one := by
  intro valid
  have wrong := valid [false] [true] (by decide)
  exact absurd wrong (by decide +kernel)

theorem two_needed : Nat.card (Column twins) = 2 := by
  have neq : column twins false ≠ column twins true :=
    (separated_iff _ _ _).mpr ⟨[],[],by decide +kernel⟩
  have inj : Function.Injective (column twins) := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (neq eq).elim
    · exact (neq eq.symm).elim
    · rfl
  have size := Nat.card_congr (Equiv.ofBijective _ ⟨inj,column_onto _⟩)
  rw [← size]
  simp

def gate : Recognizer Bool where
  machine := ⟨Option Bool,Bool,id,none,
    fun q a => if q.isSome then some (some true)
      else if a then some (some false) else none,
    fun q => if q = some true then some 0 else none⟩
  count := 1
  marked q i := decide (q = some true ∧ i = 0)

theorem missing_vs_live :
    observe gate [false] = none ∧ observe gate [true] = some [] ∧
    observe gate [true,false] = some [0] := by decide +kernel

/-- The first letter enables recording. The mark reports the
previous recorded bit, so a distinguishing letter must be internal. -/
def delay : Recognizer Bool where
  machine := ⟨Bool × Bool × Bool,Bool,id,(false,false,false),
    fun q a => some (true,q.1 && a,q.2.1),
    fun q => if q.2.2 then some 0 else none⟩
  count := 1
  marked q i := q.2.2 && decide (i = 0)

theorem first_position (xs : List Bool) :
    observe delay (false :: xs) = observe delay (true :: xs) := rfl

theorem last_position (xs : List Bool) :
    observe delay (xs ++ [false]) = observe delay (xs ++ [true]) := by
  simp only [observe,residual,run_snoc]
  cases delay.run delay.initial xs with
  | none => rfl
  | some q =>
    change Bool × Bool × Bool at q
    obtain ⟨_,_,_⟩ := q
    rfl

theorem both_sides : column delay false ≠ column delay true :=
  (separated_iff _ _ _).mpr ⟨[true],[false],by decide +kernel⟩

end Controls

end Mettapedia.Computability.RegularLanguages.Lexical.Recognizer.Observation
