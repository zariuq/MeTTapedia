module

public import Mettapedia.Machines.Cursor.SemanticTermView
public import Mettapedia.Machines.PeTTaLeafEquality

/-!
# Comparing fields with a stored term

A fixed column may itself be a term. The store is free to retain separate
representations of equal values. Its decision at a leaf is supplied by the
reader, including when that leaf lies inside a block. An occurrence with
unresolved variables is left to the matcher unless a clash already rules
it out. Neither transitivity nor reflexivity of the leaf test is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FieldComparison

open SemanticTermView

abbrev Test := Label → Label → Bool

/-- Structural matching of two values once their variables have been filled. -/
def Meets (test : Test) : Term → Term → Prop
  | .rigid a, .rigid b => test a b = true
  | .pair a x, .pair b y => Meets test a b ∧ Meets test x y
  | _, _ => False

def Closed : Term → Prop
  | .var _ => False
  | .rigid _ => True
  | .pair a b => Closed a ∧ Closed b

/-- A negative decision on either child suffices even when the other
one has a hole. -/
def both : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def compareAt (test : Test) : Term → Focus → Option Bool
  | .var _, _ => none
  | .rigid a, f => match read f with
    | .var _ => none
    | .rigid b => some (test a b)
    | .pair .. => some false
  | .pair a b, f => match read f with
    | .var _ => none
    | .rigid _ => some false
    | .pair c d => both (compareAt test a c) (compareAt test b d)

variable {test : Test} {q : Term} {f : Focus} {x y : Option Bool}

theorem both_true : both x y = some true ↔ x = some true ∧ y = some true := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

theorem both_false : both x y = some false ↔ x = some false ∨ y = some false := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

/-- Successful comparisons need no environment. -/
theorem hit : compareAt test q f = some true ↔ Meets test q f.denote := by
  induction q generalizing f with
  | var n => cases f.denote <;> simp [compareAt, Meets]
  | rigid a =>
    rw [← read_correct f]
    cases h : read f <;> simp [compareAt, h, View.denote, Meets]
  | pair a b ha hb =>
    rw [← read_correct f]
    cases h : read f <;> simp [compareAt, h, View.denote, Meets, both_true, ha, hb]

/-- Every detected clash persists under arbitrary fillings of the
query and the record, including fillings shared by several positions. -/
theorem clash (no : compareAt test q f = some false) (left right : Nat → Term) :
    ¬ Meets test (substitute left q) (substitute right f.denote) := by
  induction q generalizing f with
  | var n => simp [compareAt] at no
  | rigid a =>
    rw [← read_correct f]
    cases h : read f <;> simp [compareAt, h, View.denote, substitute, Meets] at no ⊢
    exact no
  | pair a b ha hb =>
    rw [← read_correct f]
    cases h : read f with
    | var n => simp [compareAt, h] at no
    | rigid l => simp [View.denote, substitute, Meets]
    | pair c d =>
      simp only [compareAt, h, both_false] at no
      simp only [View.denote, substitute, Meets]
      rintro ⟨first, rest⟩
      exact no.elim (fun h => ha h first) (fun h => hb h rest)

theorem determined (cq : Closed q) (cf : Closed f.denote) :
    ∃ b, compareAt test q f = some b := by
  induction q generalizing f with
  | var n => cases cq
  | rigid a =>
    rw [← read_correct f] at cf
    cases h : read f <;> simp [compareAt, h, View.denote, Closed] at cf ⊢
  | pair a b ha hb =>
    rw [← read_correct f] at cf
    cases h : read f with
    | var n => simp [h, View.denote, Closed] at cf
    | rigid l => exact ⟨false, by simp [compareAt, h]⟩
    | pair c d =>
      simp only [Closed] at cq
      simp only [h, View.denote, Closed] at cf
      obtain ⟨u, hu⟩ := ha cq.1 cf.1
      obtain ⟨v, hv⟩ := hb cq.2 cf.2
      exact ⟨u && v, by cases u <;> cases v <;> simp [compareAt, h, hu, hv, both]⟩


/-- Retain all unresolved rows. A substitution used by the language may
differ on every occurrence, even between two copies of the same term. -/
def candidate (test : Test) (q : Term) (f : Focus) : Bool :=
  compareAt test q f != some false

theorem ordered {A B : Type} (rows : List A) (atRow : A → Focus) (answers : A → List B)
    (support : ∀ a ∈ rows, answers a ≠ [] → ∃ left right,
      Meets test (substitute left q) (substitute right (atRow a).denote)) :
    (rows.filter (fun a => candidate test q (atRow a))).flatMap answers =
      rows.flatMap answers := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih fun b hb => support b (List.mem_cons_of_mem _ hb)
    by_cases h : candidate test q (atRow a) = true
    · simp [h, tail]
    · have failed : compareAt test q (atRow a) = some false := by
        simpa [candidate] using h
      have empty : answers a = [] := by
        by_contra active
        obtain ⟨le, ri, ok⟩ := support a List.mem_cons_self active
        exact clash failed le ri ok
      simp [h, empty, tail]

open scoped Classical in
/-- On closed records the cursor alone suffices, including for counts. -/
theorem closed_filter {A : Type} (rows : List A) (atRow : A → Focus) (cq : Closed q)
    (closed : ∀ a ∈ rows, Closed (atRow a).denote) :
    rows.filter (fun a => candidate test q (atRow a)) =
      rows.filter (fun a => decide (Meets test q (atRow a).denote)) := by
  apply List.filter_congr
  intro a ha
  obtain ⟨b, hb⟩ := determined (test := test) cq (closed a ha)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← hit, hb]
  cases b <;> simp [candidate, hb]


/-- A pattern can use the same subterm more than once. Follow a
syntactic path to that subterm before doing any substitution. -/
def component : Term → Path → Option Term
  | t, [] => some t
  | .pair a _, .first :: ps => component a ps
  | .pair _ b, .rest :: ps => component b ps
  | _, _ => none

theorem component_after {p : Path} {piece : Term} (atPath : component q p = some piece)
    (env : Nat → Term) :
    component (substitute env q) p = some (substitute env piece) := by
  induction p generalizing q with
  | nil => simp only [component, Option.some.injEq] at atPath; rw [atPath, component]
  | cons dir p ih =>
    cases q with
    | pair a b => cases dir <;> exact ih atPath
    | _ => cases dir <;> cases atPath

theorem leaf {r piece : Term} {p : Path} {y : Label} (matchesRow : Meets test q r)
    (question : component q p = some piece) (seen : project r p = .rigid y) :
    ∃ x, piece = .rigid x ∧ test x y = true := by
  induction p generalizing q r with
  | nil =>
    simp only [component,Option.some.injEq] at question
    subst piece
    cases r <;> simp [project] at seen
    subst y
    cases q <;> simp_all [Meets]
  | cons dir p ih =>
    cases q with
    | pair a b =>
      cases r with
      | pair c d =>
        rw [Meets] at matchesRow
        cases dir
        · exact ih matchesRow.1 question seen
        · exact ih matchesRow.2 question seen
      | _ => cases dir <;> cases seen
    | _ => cases dir <;> cases question

/-- Only fields proved distinguishable by *every* common witness may
be compared by the posting. No global equality quotient is needed. -/
def Separates (test : Test) (key : Label → Option Nat) : Prop :=
  ∀ x a b i j, test x a → test x b → key a = some i → key b = some j → i = j

def keyAt (key : Label → Option Nat) (r : Focus) (p : Path) : Option Nat :=
  match observe r p with
  | .rigid a => key a
  | _ => none

def related (key : Label → Option Nat) (r : Focus) (p s : Path) : Bool :=
  match keyAt key r p, keyAt key r s with
  | some i, some j => i == j
  | _, _ => true

theorem selected {key : Label → Option Nat} {piece : Term} {p s : Path}
    (separates : Separates test key)
    (a : component q p = some piece) (b : component q s = some piece)
    (le ri : Nat → Term)
    (solution : Meets test (substitute le q) (substitute ri f.denote)) :
    related key f p s = true := by
  have observed : ∀ t i, component q t = some piece → keyAt key f t = some i →
      ∃ x y, substitute le piece = .rigid x ∧ test x y = true ∧ key y = some i := by
    intro t i h found
    rw [keyAt, observe_correct] at found
    cases e : project f.denote t with
    | rigid y =>
      have stable := known_projection_stable ri f.denote t (by simp [e])
      obtain ⟨x, eq, ok⟩ := leaf solution (component_after h le) (stable.trans e)
      exact ⟨x, y, eq, ok, by simpa [e] using found⟩
    | _ => simp [e] at found
  unfold related
  cases h : keyAt key f p with
  | none => rfl
  | some i =>
    cases g : keyAt key f s with
    | none => rfl
    | some j =>
      obtain ⟨x, y, eq, ok, yi⟩ := observed _ _ a h
      obtain ⟨x', z, eq', ok', zj⟩ := observed _ _ b g
      cases Term.rigid.inj (eq.symm.trans eq')
      exact beq_iff_eq.mpr (separates x y z i j ok ok' yi zj)

def symbol : Label → Option Nat
  | .symbol i => some i
  | _ => none

/-- Exact symbol matching is sufficient even with arbitrary promotion
or observational equality on non-symbolic leaves. -/
theorem symbol_separates (exactSymbol : ∀ x i, test x (.symbol i) → x = .symbol i) :
    Separates test symbol := by
  intro x a b i j meetsA meetsB first second
  cases a <;> simp [symbol] at first
  cases b <;> simp [symbol] at second
  subst i; subst j
  exact Label.symbol.inj ((exactSymbol _ _ meetsA).symm.trans (exactSymbol _ _ meetsB))

namespace Controls

open PeTTaLeafEquality (Num valueEq)

/-- The observer here compares the values of two known finite
representations. Data constructors retain their identities. -/
def byValue (table : Nat → Num) : Test
  | .opaque 1 i, .opaque 1 j => valueEq (table i) (table j)
  | a, b => decide (a = b)

def asNumber : Nat → Num
  | 0 => .int 1
  | _ => .fin 1

def boxed (leaf : Term) : Term := .pair (.rigid (.symbol 4)) (.pair leaf (.rigid (.ending .expression)))
def stored (label : Label) : Focus := .value (flat .expression [.rigid (.symbol 4), .rigid label])

theorem wrong_observer :
    let query := boxed (.rigid (.opaque 1 0))
    let row := stored (.opaque 1 1)
    compareAt (fun a b => decide (a = b)) query row = some false ∧
    compareAt (byValue asNumber) query row = some true := by
  simp only [boxed, stored, flat, compareAt, SemanticTermView.read, both]
  decide

theorem nonreflexive :
    let row := stored (.opaque 2 0)
    let ignores := fun a b => a != Label.opaque 2 0 && a == b
    compareAt ignores row.denote row = some false := by
  simp only [stored, flat, compareAt, SemanticTermView.read, both, Focus.denote, denote_block,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Stored.denote]
  decide

theorem open_and_closed :
    let question := boxed (.var 3)
    let values := flat .listValue [.rigid (.symbol 4), .rigid (.opaque 1 1)]
    compareAt (byValue asNumber) question (stored (.opaque 1 1)) = none ∧
    compareAt (byValue asNumber) question (.value values) = some false := by
  simp only [boxed, stored, flat, compareAt, SemanticTermView.read, both]
  decide


theorem projected_symbols : Separates (byValue asNumber) symbol := by
  apply symbol_separates
  intro x i h
  cases x <;> simp [byValue] at h ⊢
  assumption

def rawKey : Label → Option Nat
  | .opaque 1 i => some i
  | _ => none

/-- The two record numbers have distinct physical keys. The same
ground number can nevertheless match both, so a link must not use them. -/
theorem numeric_collision : ¬ Separates (byValue asNumber) rawKey := by
  intro separates
  have bad := separates (.opaque 1 0) (.opaque 1 0) (.opaque 1 1) 0 1
    (by decide) (by decide) rfl rfl
  contradiction

theorem repeated_symbol :
    let diff := Focus.value (flat .expression [.rigid (.symbol 1), .rigid (.symbol 2)])
    let openRow := Focus.value (flat .expression [.rigid (.symbol 1), .var 2])
    ¬ related symbol diff [.first] [.rest, .first] ∧
    related symbol openRow [.first] [.rest, .first] := by
  simp only [related, keyAt, flat, observe_correct, Focus.denote, denote_block,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Stored.denote, project]
  decide

end Controls

end Mettapedia.Machines.Cursor.FieldComparison
