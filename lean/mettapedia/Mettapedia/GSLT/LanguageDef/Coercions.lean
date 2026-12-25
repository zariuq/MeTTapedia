module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Coercions that need not be written

Some operators only take an expression of one sort into another sort, such as a natural number into
the integers. Many languages let the writer leave such coercions out: in `n = -1` the variable `n`
may be a natural number. The reader inserts them again.

* A term is a reading of a text if it arises by inserting coercions (`Reads`). At most one term of a
  given sort is a reading of a given text, whatever the text is, exactly if there is at most one chain
  of coercions from one sort to another (`unique_iff`).
* Then `insert` finds this reading, and it refuses a text exactly if it has none
  (`insert_eq_some_iff`).
* So a printer may leave out all coercions (`strip`), and reading gives the term back
  (`insert_strip`).

The terms are those of a binding signature, so coercions may also be left out below a binder. In a
grammar such coercions are the productions with one nonterminal and no symbol.

Only chains in the direction of the coercions matter. With coercions from two sorts into the same two
other sorts, the arrows form a cycle if their direction is forgotten. Nevertheless all readings are
unique (`Examples.crossed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Coercions

open Mettapedia.OSLF.Binding

variable {S : Signature}

/-! ## Chains of coercions -/

/-- The coercions from `a` to `b` in a set of operators: those that build a term of the sort `b` from
one argument of the sort `a`, and bind no variable in it. -/
def Arrow (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) (a b : S.Srt) : Type :=
  {o : S.Op b // o ∈ @C b ∧ S.arity o = [([], a)]}

variable {C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)} {Γ : Ctx S} {a b s : S.Srt}

/-- The sorts with the coercions between them. -/
abbrev graph (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) : Quiver S.Srt := ⟨Arrow C⟩

/-- Coercions that can be applied one after the other. -/
abbrev Chain (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) (a b : S.Srt) : Type := @Quiver.Path S.Srt (graph C) a b

@[match_pattern] abbrev Chain.nil : Chain C a a := @Quiver.Path.nil S.Srt (graph C) a

@[match_pattern] abbrev Chain.cons {c : S.Srt} (p : Chain C a b) (f : Arrow C b c) : Chain C a c :=
  @Quiver.Path.cons S.Srt (graph C) a b c p f

def Arrow.apply (f : Arrow C a b) (t : Term S Γ a) : Term S Γ b :=
  .op f.1 (cast (by rw [f.2.2]) (Args.cons (bs := []) (as := []) t .nil))

/-- Apply all coercions of a chain. -/
def along : {b : S.Srt} → Chain C a b → Term S Γ a → Term S Γ b
  | _, .nil, t => t
  | _, .cons p f, t => Arrow.apply f (along p t)

/-- A coercion and its argument can be read off the result. -/
theorem Arrow.apply_injective {a' : S.Srt} {f : Arrow C a b} {f' : Arrow C a' b} {t : Term S Γ a}
    {t' : Term S Γ a'} (h : f.apply t = f'.apply t') : a = a' ∧ HEq f f' ∧ HEq t t' := by
  obtain ⟨o, known, one⟩ := f
  obtain ⟨o', known', one'⟩ := f'
  obtain ⟨rfl, args⟩ := Term.op.inj h
  obtain rfl : a = a' := by simpa using one.symm.trans one'
  exact ⟨rfl, .rfl, heq_of_eq (Args.cons.inj ((cast_inj _).mp (eq_of_heq args))).1⟩

/-- Different chains give different terms, already if they start at a variable. -/
theorem along_injective {v : Var Γ a} {p q : Chain C a b}
    (h : along p (.var v) = along q (.var v)) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q g => cases h
  | cons p f ih =>
    cases q with
    | nil => cases h
    | cons q g =>
      obtain ⟨rfl, same, rest⟩ := Arrow.apply_injective h
      rw [ih (eq_of_heq rest), eq_of_heq same]

/-! ## Texts and their readings -/

mutual

/-- Terms as they are written. The arguments of an operator may have other sorts than it asks for. -/
inductive Written (S : Signature) : Ctx S → Type where
  | var {Γ : Ctx S} {s : S.Srt} : Var Γ s → Written S Γ
  | op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) : WrittenArgs S (S.arity o) Γ → Written S Γ

/-- The written arguments of an operator, each below the variables that it binds there. -/
inductive WrittenArgs (S : Signature) : List (List S.Srt × S.Srt) → Ctx S → Type where
  | nil {Γ : Ctx S} : WrittenArgs S [] Γ
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} :
      Written S (bs ++ Γ) → WrittenArgs S as Γ → WrittenArgs S ((bs, s) :: as) Γ

end

mutual

/-- The term arises from the text by inserting coercions before the text and before its parts. -/
inductive Reads (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) :
    {Γ : Ctx S} → {s : S.Srt} → Written S Γ → Term S Γ s → Prop where
  | var {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) : Reads C (.var v) (.var v)
  | op {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {ws : WrittenArgs S (S.arity o) Γ}
      {ts : Args S (S.arity o) Γ} : ReadsArgs C ws ts → Reads C (.op o ws) (.op o ts)
  | coerce {Γ : Ctx S} {a b : S.Srt} {w : Written S Γ} {t : Term S Γ a} (f : Arrow C a b) :
      Reads C w t → Reads C w (f.apply t)

inductive ReadsArgs (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → WrittenArgs S as Γ → Args S as Γ → Prop where
  | nil {Γ : Ctx S} : ReadsArgs C (Γ := Γ) .nil .nil
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {Γ : Ctx S}
      {w : Written S (bs ++ Γ)} {t : Term S (bs ++ Γ) s} {ws : WrittenArgs S as Γ} {ts : Args S as Γ} :
      Reads C w t → ReadsArgs C ws ts → ReadsArgs C (.cons w ws) (.cons t ts)

end

/-- The readings of a text, given those of its parts: a chain of coercions stands before its head. -/
private def Headed (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) :
    {Γ : Ctx S} → {s : S.Srt} → Written S Γ → Term S Γ s → Prop
  | _, s, .var (s := a) v, t => ∃ p : Chain C a s, along p (.var v) = t
  | _, s, .op (s := a) o ws, t => ∃ ts, ReadsArgs C ws ts ∧ ∃ p : Chain C a s, along p (.op o ts) = t

private theorem Headed.coerce {w : Written S Γ} {t : Term S Γ a} (f : Arrow C a b) (h : Headed C w t) :
    Headed C w (f.apply t) := by
  cases w with
  | var v =>
    obtain ⟨p, rfl⟩ := h
    exact ⟨p.cons f, rfl⟩
  | op o ws =>
    obtain ⟨ts, args, p, rfl⟩ := h
    exact ⟨ts, args, p.cons f, rfl⟩

private theorem Reads.headed {w : Written S Γ} {t : Term S Γ s} (h : Reads C w t) : Headed C w t :=
  Reads.rec (motive_1 := fun w t _ => Headed C w t) (motive_2 := fun _ _ _ => True)
    (fun _ => ⟨.nil, rfl⟩) (fun _ _ _ args _ => ⟨_, args, .nil, rfl⟩)
    (fun f _ ih => ih.coerce f)
    trivial (fun _ _ _ _ => trivial) h

theorem Reads.along {w : Written S Γ} {t : Term S Γ a} (h : Reads C w t) :
    ∀ {b : S.Srt} (p : Chain C a b), Reads C w (along p t)
  | _, .nil => h
  | _, .cons p f => .coerce f (h.along p)

theorem reads_var_iff {v : Var Γ a} {t : Term S Γ s} :
    Reads C (.var v) t ↔ ∃ p : Chain C a s, Coercions.along p (.var v) = t :=
  ⟨Reads.headed, by rintro ⟨p, rfl⟩; exact (Reads.var v).along p⟩

theorem reads_op_iff {o : S.Op a} {ws : WrittenArgs S (S.arity o) Γ} {t : Term S Γ s} :
    Reads C (.op o ws) t ↔
      ∃ ts, ReadsArgs C ws ts ∧ ∃ p : Chain C a s, Coercions.along p (.op o ts) = t :=
  ⟨Reads.headed, by rintro ⟨ts, args, p, rfl⟩; exact (Reads.op o args).along p⟩

/-! ## Inserting the coercions -/

mutual

/-- Read a text at a sort. Before each head stands the chain that `find` gives. -/
def insert (find : ∀ a b, Option (Chain C a b)) :
    {Γ : Ctx S} → Written S Γ → (s : S.Srt) → Option (Term S Γ s)
  | _, .var (s := a) v, s => (find a s).map fun p => along p (.var v)
  | _, .op (s := a) o ws, s =>
    (insertArgs find ws).bind fun ts => (find a s).map fun p => along p (.op o ts)

def insertArgs (find : ∀ a b, Option (Chain C a b)) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → WrittenArgs S as Γ → Option (Args S as Γ)
  | _, _, .nil => some .nil
  | _, _, .cons (s := s) w ws => (insert find w s).bind fun t => (insertArgs find ws).map (.cons t)

end

/-- One function can find every chain exactly if there is at most one between any two sorts. -/
theorem exists_find_iff : (∃ find : ∀ a b, Option (Chain C a b), ∀ a b p, find a b = some p) ↔
    ∀ a b, Subsingleton (Chain C a b) := by
  classical
  constructor
  · rintro ⟨find, all⟩ a b
    exact ⟨fun p q => Option.some.inj ((all a b p).symm.trans (all a b q))⟩
  · intro one
    exact ⟨fun a b => if h : Nonempty (Chain C a b) then some h.some else none, fun a b p =>
      (dite_eq_left ⟨p⟩).trans (congrArg some ((one a b).elim _ p))⟩

section Insert

variable {find : ∀ a b, Option (Chain C a b)}

mutual

/-- **If `find` finds every chain, `insert` finds exactly the readings.** -/
theorem insert_eq_some_iff (all : ∀ a b p, find a b = some p) : ∀ {Γ : Ctx S} {w : Written S Γ}
    {s : S.Srt} {t : Term S Γ s}, insert find w s = some t ↔ Reads C w t
  | _, .var v, s, t => by
    rw [reads_var_iff, insert, Option.map_eq_some_iff]
    exact exists_congr fun p => and_iff_right (all _ _ p)
  | _, .op o ws, s, t => by
    rw [reads_op_iff, insert, Option.bind_eq_some_iff]
    simp only [insertArgs_eq_some_iff all, Option.map_eq_some_iff]
    exact exists_congr fun ts => and_congr_right fun _ => exists_congr fun p => and_iff_right (all _ _ p)

theorem insertArgs_eq_some_iff (all : ∀ a b p, find a b = some p) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} {ws : WrittenArgs S as Γ} {ts : Args S as Γ},
      insertArgs find ws = some ts ↔ ReadsArgs C ws ts
  | _, _, .nil, .nil => by simp only [insertArgs, ReadsArgs.nil]
  | _, _, .cons w ws, .cons t ts => by
    simp only [insertArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      insert_eq_some_iff all, insertArgs_eq_some_iff all]
    constructor
    · rintro ⟨t, first, ts, rest, same⟩
      cases same
      exact .cons first rest
    · intro h
      cases h with
      | cons first rest => exact ⟨t, first, ts, rest, rfl⟩

end

end Insert

/-- **Every text determines the term that is meant, exactly if there is at most one chain of coercions
from one sort to another.** -/
theorem unique_iff :
    (∀ ⦃Γ : Ctx S⦄ (w : Written S Γ) ⦃s : S.Srt⦄ (t u : Term S Γ s), Reads C w t → Reads C w u → t = u) ↔
      ∀ a b, Subsingleton (Chain C a b) := by
  constructor
  · intro unique a b
    refine ⟨fun p q => ?_⟩
    have start : Reads C (.var (Γ := [a]) .zero) (.var .zero) := .var _
    exact along_injective (unique _ _ _ (start.along p) (start.along q))
  · intro one Γ w s t u ht hu
    obtain ⟨find, all⟩ := exists_find_iff.mpr one
    exact Option.some.inj (((insert_eq_some_iff all).mpr ht).symm.trans ((insert_eq_some_iff all).mpr hu))

/-! ## Leaving the coercions out -/

section Strip

/-- The argument of an operator that has one argument and binds nothing. -/
def WrittenArgs.only : {as : List (List S.Srt × S.Srt)} → WrittenArgs S as Γ → (∃ a, as = [([], a)]) →
    Written S Γ
  | _, .nil, one => absurd one (by simp)
  | _, .cons (bs := bs) w _, one => cast (by obtain ⟨_, same⟩ := one; simp_all) w

instance (as : List (List S.Srt × S.Srt)) : Decidable (∃ a, as = [([], a)]) :=
  match as with
  | [([], a)] => isTrue ⟨a, rfl⟩
  | [] => isFalse (by simp)
  | (_ :: _, _) :: _ => isFalse (by simp)
  | (_, _) :: _ :: _ => isFalse (by simp)

variable [∀ s, DecidablePred (· ∈ @C s)]

mutual

/-- The text of a term without its coercions. -/
def strip (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) [∀ s, DecidablePred (· ∈ @C s)] :
    {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Written S Γ
  | _, _, .var v => .var v
  | _, s, .op o args =>
    if h : o ∈ @C s ∧ ∃ a, S.arity o = [([], a)] then (stripArgs C args).only h.2
    else .op o (stripArgs C args)

def stripArgs (C : ∀ ⦃s : S.Srt⦄, Set (S.Op s)) [∀ s, DecidablePred (· ∈ @C s)] :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → WrittenArgs S as Γ
  | _, _, .nil => .nil
  | _, _, .cons t ts => .cons (strip C t) (stripArgs C ts)

end

omit [∀ s, DecidablePred (· ∈ @C s)] in
private theorem ReadsArgs.only {as : List (List S.Srt × S.Srt)} {ws : WrittenArgs S as Γ}
    {ts : Args S as Γ} (h : ReadsArgs C ws ts) (one : as = [([], a)]) :
    ∃ t : Term S Γ a, ts = cast (by rw [one]) (Args.cons (bs := []) (as := []) t .nil) ∧
      Reads C (ws.only ⟨a, one⟩) t := by
  subst one
  cases h with
  | cons first rest =>
    cases rest
    exact ⟨_, rfl, first⟩

mutual

/-- Every term is a reading of its text without coercions. -/
theorem reads_strip : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), Reads C (strip C t) t
  | _, _, .var v => .var v
  | _, s, .op o args => by
    unfold strip
    split
    · rename_i h
      obtain ⟨a, one⟩ := h.2
      obtain ⟨t, same, inner⟩ := (reads_stripArgs args).only one
      rw [show Term.op o args = Arrow.apply (C := C) ⟨o, h.1, one⟩ t from congrArg (Term.op o) same]
      exact .coerce _ inner
    · exact .op o (reads_stripArgs args)

theorem reads_stripArgs : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (args : Args S as Γ),
    ReadsArgs C (stripArgs C args) args
  | _, _, .nil => .nil
  | _, _, .cons t ts => .cons (reads_strip t) (reads_stripArgs ts)

end

/-- **A term is read back from its text without coercions**, if there is at most one chain of
coercions from one sort to another. -/
theorem insert_strip {find : ∀ a b, Option (Chain C a b)} (all : ∀ a b p, find a b = some p)
    (t : Term S Γ s) : insert find (strip C t) s = some t :=
  (insert_eq_some_iff all).mpr (reads_strip t)

end Strip

/-! ## Examples -/

namespace Examples

/-- If no coercion starts where another one ends, only different coercions between the same two sorts
can give two chains. -/
theorem chains_unique (one : ∀ a b, Subsingleton (Arrow C a b))
    (short : ∀ {a b c}, Arrow C a b → Arrow C b c → False) (a b : S.Srt) : Subsingleton (Chain C a b) := by
  refine ⟨fun p q => ?_⟩
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q g =>
      cases q with
      | nil => exact (short g g).elim
      | cons _ h => exact (short h g).elim
  | cons p f =>
    cases p with
    | cons _ h => exact (short h f).elim
    | nil =>
      cases q with
      | nil => exact (short f f).elim
      | cons q g =>
        cases q with
        | cons _ h => exact (short h g).elim
        | nil => rw [(one _ _).elim f g]

inductive Kind
  | nat | int | prop

inductive Operator : Kind → Type
  | neg : Operator .int
  | eq : Operator .prop
  | all : Operator .prop
  | cast : Operator .int
  | castNeg : Operator .int

/-- Natural numbers and integers. `neg n` negates an integer, `eq m n` compares two integers, and
`all n, P n` binds a natural number. `cast` takes a natural number to itself as an integer, and
`castNeg` takes it to its negative. -/
abbrev numbers : Signature where
  Srt := Kind
  Op := Operator
  arity
    | .neg => [([], .int)]
    | .eq => [([], .int), ([], .int)]
    | .all => [([.nat], .prop)]
    | .cast | .castNeg => [([], .nat)]

def isCast : {s : Kind} → Operator s → Bool
  | _, .cast => true
  | _, _ => false

/-- Only `cast` may be left out. -/
abbrev casts : ∀ ⦃s : Kind⦄, Set (Operator s) := fun _ => {o | isCast o}

theorem casts_unique : ∀ a b, Subsingleton (Chain (S := numbers) casts a b) :=
  chains_unique
    (fun a b => ⟨fun ⟨o, known, _⟩ ⟨o', known', _⟩ => Subtype.ext (by
      cases o <;> cases o' <;> first | rfl | (cases known; done) | cases known')⟩)
    (fun ⟨o, known, _⟩ ⟨o', known', one'⟩ => by
      cases o <;> cases o' <;> first | (cases known; done) | (cases known'; done) | cases one')

/-- `all n, cast n = - cast n` -/
def meant : Term numbers [] Kind.prop :=
  let n : Term numbers [Kind.nat] Kind.int :=
    .op Operator.cast (.cons (S := numbers) (bs := []) (.var .zero) .nil)
  .op Operator.all (.cons (S := numbers) (bs := [Kind.nat])
    (.op Operator.eq (.cons (S := numbers) (bs := []) n
      (.cons (bs := []) (.op Operator.neg (.cons (S := numbers) (bs := []) n .nil)) .nil))) .nil)

/-- `all n, n = - n` -/
def text : Written numbers [] :=
  let n : Written numbers [Kind.nat] := .var .zero
  .op Operator.all (.cons (S := numbers) (bs := [Kind.nat])
    (.op Operator.eq (.cons (S := numbers) (bs := []) n
      (.cons (bs := []) (.op Operator.neg (.cons (S := numbers) (bs := []) n .nil)) .nil))) .nil)

example : strip casts meant = text := rfl

/-- Reading inserts both coercions again, below the binder. -/
example {find : ∀ a b, Option (Chain (S := numbers) casts a b)} (all : ∀ a b p, find a b = some p) :
    insert find text Kind.prop = some meant := insert_strip all meant

/-- If `castNeg` may be left out as well, the text `n` has two readings as an integer. -/
example :
    let both : ∀ ⦃s : Kind⦄, Set (Operator s) := fun _ => Set.univ
    ∃ t u : Term numbers [Kind.nat] Kind.int, t ≠ u ∧ Reads both (.var .zero) t ∧
      Reads both (.var .zero) u :=
  ⟨Arrow.apply ⟨.cast, trivial, rfl⟩ (.var .zero), Arrow.apply ⟨.castNeg, trivial, rfl⟩ (.var .zero),
    (by intro same; cases same), .coerce _ (.var _), .coerce _ (.var _)⟩

/-- Two lower and two upper sorts, with a coercion from each lower sort to each upper one. -/
abbrev crossed : Signature where
  Srt := Bool × Bool
  Op s := {_i : Bool // s.1 = true}
  arity o := [([], (false, o.1))]

/-- Without their directions the four coercions form a cycle. All readings are unique nevertheless. -/
theorem crossed_unique : ∀ a b, Subsingleton (Chain (S := crossed) (fun _ => Set.univ) a b) :=
  chains_unique
    (fun a b => ⟨fun ⟨o, _, one⟩ ⟨o', _, one'⟩ => Subtype.ext (Subtype.ext (by
      have := one.trans one'.symm
      simpa using this))⟩)
    (fun {_ b _} ⟨o, _, _⟩ ⟨o', _, one'⟩ => by
      have same : (false, o'.1) = b := by simpa using one'
      have upper := o.2
      rw [← same] at upper
      cases upper)

end Examples

end Mettapedia.GSLT.LanguageDef.Coercions
