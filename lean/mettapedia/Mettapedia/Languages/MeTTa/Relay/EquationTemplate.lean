module

public import Mettapedia.Languages.MeTTa.Relay.OpenConstructorLayer

/-!
# A paired template for the two spines of a constructor computation

A law quantifies over shared arguments and fields. In a call the
indices and a second copy of the parameters intervene. These extra
positions are consumed, never substituted into the equation. They
will be checked against its left side by the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationTemplate

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid Entry)
open InductionClient (Request)
open InductionEquations (Equation constructor shared law)
open ConstructorLayer (supply supply_bind)

variable {n m h k w : Nat}

inductive Binds : Nat → {n : Nat} → Equation n → Prop where
  | endAt {n : Nat} (e : Equation n) : Binds 0 e
  | next {n k : Nat} {e : Equation (n+1)} (a : Term n) :
      Binds k e → Binds (k+1) (e.bind a)

theorem fields_bind {d : InductionArticle.Article} {qs : List Shape}
    {body ctor motive op arm : Term n} {prior : List (Term n)} {e : Equation n}
    (built : constructor d qs body ctor motive op arm prior = some e) :
    Binds qs.length e := by
  induction qs generalizing n with
  | nil => exact .endAt _
  | cons q qs ih =>
    cases body <;> try contradiction
    rw [constructor] at built
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨eq, made, out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    exact .next _ (ih made)

theorem shared_binds {q : Request} {i : Nat} {row : Entry} {T : Term n}
    {args : List (Term n)} {e : Equation n}
    (built : shared q i row h T args = some e) : Binds (row.printed.length + h) e := by
  induction h generalizing n with
  | zero =>
    simp [shared, Option.bind_eq_some_iff] at built
    obtain ⟨_, _, _, _, _, _, constructed⟩ := built
    exact fields_bind constructed
  | succ h ih =>
    cases T <;> try contradiction
    rw [shared] at built
    obtain ⟨_, made, out⟩ := Option.bind_eq_some_iff.mp built
    cases out
    exact .next _ (ih made)

def headerSize (q : Request) := q.family.params + 1 + q.family.constructors.length

theorem law_binds {q : Request} {e : Equation 0} (i : Fin q.family.constructors.length)
    (built : law q i.val = some e) :
    Binds (q.family.constructors[i].printed.length + headerSize q) e := by
  simp [law, Option.bind_eq_some_iff] at built
  exact shared_binds built.choose_spec.2

def ignoreSlots : Nat → Term n → Term n
  | 0, t => t
  | k+1, t => .lam (rename wk (ignoreSlots k t))

def pair : Nat → {n : Nat} → Equation n → Option (Term n)
  | 0, _, e => some (.pair e.left e.right)
  | k+1, _, ⟨.pi _ T, .lam l, .lam r⟩ => (pair k ⟨T, l, r⟩).map Tm.lam
  | _+1, _, _ => none

def pack (w k : Nat) : Nat → {n : Nat} → Equation n → Option (Term n)
  | 0, _, e => (pair k e).map (ignoreSlots w)
  | h+1, _, ⟨.pi _ T, .lam l, .lam r⟩ => (pack w k h ⟨T, l, r⟩).map Tm.lam
  | _+1, _, _ => none

/-- Only the leading binders of a paired template are instructions;
a lambda occurring in the residual is data. -/
def feed : Term n → List (Term n) → Option (Term n)
  | t, [] => some t
  | .lam b, x :: xs => feed (inst0 x b) xs
  | _, _ :: _ => none

theorem feed_append (t : Term n) (xs ys : List (Term n)) :
    feed t (xs ++ ys) = (feed t xs).bind (fun f => feed f ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => cases t <;> first | rfl | exact ih _

theorem feed_skip (σ : Sub Nat n m) (t : Term n) (skip rest : List (Term m)) :
    feed (subst σ (ignoreSlots skip.length t)) (skip ++ rest) =
    feed (subst σ t) rest := by
  induction skip with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, ignoreSlots, subst, subst_liftSub_wk, List.cons_append,
      feed, inst0_rename_wk, ih]

/-- The delimiter is structural. In particular supplying a function
cannot manufacture a new argument slot after the output pair. -/
inductive Delimited : Nat → {n : Nat} → Term n → Prop where
  | result {n : Nat} (l r : Term n) : Delimited 0 (.pair l r)
  | accept {n k : Nat} {b : Term (n+1)} :
      Delimited k b → Delimited (k+1) (.lam b)

theorem Delimited.change {t : Term n} (d : Delimited k t) (σ : Sub Nat n m) :
    Delimited k (subst σ t) := by
  induction d generalizing m with
  | result => exact .result ..
  | accept _ ih => exact .accept (ih _)

theorem Delimited.exactly {t l r : Term n} (d : Delimited k t) {xs : List (Term n)}
    (yes : feed t xs = some (.pair l r)) : xs.length = k := by
  induction xs generalizing k t with
  | nil => cases d <;> first | rfl | cases yes
  | cons x xs ih =>
    cases d with
    | result => contradiction
    | accept ok => exact congrArg Nat.succ (ih (ok.change (subst0 x)) yes)

theorem Delimited.skip {t : Term n} (d : Delimited k t) (w : Nat) :
    Delimited (k+w) (ignoreSlots w t) := by
  induction w with
  | zero => exact d
  | succ w ih =>
    rw [ignoreSlots]
    exact .accept (by simpa using ih.change (renSub wk))

theorem pair_for {e : Equation n} (b : Binds k e) :
    ∃ t, pair k e = some t ∧ Delimited k t := by
  induction b with
  | endAt => exact ⟨_, rfl, .result ..⟩
  | next a _ ih =>
    obtain ⟨t, h, done⟩ := ih
    exact ⟨.lam t, by simp [Equation.bind, pair, h], .accept done⟩

theorem pack_for {e : Equation n} (b : Binds (k+h) e) (w : Nat) :
    ∃ t, pack w k h e = some t ∧ Delimited (k+w+h) t := by
  induction h generalizing n with
  | zero =>
    obtain ⟨t, h, done⟩ := pair_for (k := k) b
    exact ⟨_, by rw [pack, h, Option.map_some], done.skip w⟩
  | succ h ih =>
    cases b with
    | next a prior =>
      obtain ⟨t, done, ok⟩ := ih prior
      exact ⟨.lam t, by simp [Equation.bind, pack, done], .accept ok⟩

def outputs (e : Equation n) : Term n := .pair e.left e.right

theorem pair_reads {e : Equation n} {t : Term n} (σ : Sub Nat n m)
    (xs : List (Term m)) (made : pair xs.length e = some t) :
    feed (subst σ t) xs = (supply (e.change σ) xs).map outputs := by
  induction xs generalizing n with
  | nil =>
    cases made
    rfl
  | cons x xs ih =>
    obtain ⟨T, l, r⟩ := e
    cases T <;> try contradiction
    cases l <;> try contradiction
    cases r <;> try contradiction
    rename_i a t' b c
    let eq : Equation (_+1) := ⟨t', b, c⟩
    change (pair xs.length eq).map Tm.lam = some t at made
    obtain ⟨u, ok, rfl⟩ := Option.map_eq_some_iff.mp made
    change feed (subst σ (.lam u)) (x::xs) =
      (supply ((eq.bind a).change σ) (x::xs)).map outputs
    rw [ConstructorLayer.supply_bind, subst, feed,
      TypedEquality.Normalization.inst0_subst_liftSub, ih _ ok]

/-- Reading the two spines in order has exactly the result of supplying
the actual arguments to the original typed equation. No comparison
of their normal forms enters this statement. -/
theorem pack_reads {e : Equation n} {t : Term n} (σ : Sub Nat n m)
    (header skip xs : List (Term m))
    (made : pack skip.length xs.length header.length e = some t) :
    feed (subst σ t) (header ++ skip ++ xs) =
      (supply (e.change σ) (header ++ xs)).map outputs := by
  induction header generalizing n with
  | nil =>
    rw [List.length_nil, pack] at made
    obtain ⟨u, ok, rfl⟩ := Option.map_eq_some_iff.mp made
    rw [List.nil_append, List.nil_append, feed_skip, pair_reads σ xs ok]
  | cons x ys ih =>
    obtain ⟨T, l, r⟩ := e
    cases T <;> try contradiction
    cases l <;> try contradiction
    cases r <;> try contradiction
    rename_i a t' b c
    let eq : Equation (_+1) := ⟨t', b, c⟩
    change (pack skip.length xs.length ys.length eq).map Tm.lam = some t at made
    obtain ⟨u, ok, rfl⟩ := Option.map_eq_some_iff.mp made
    change feed (subst σ (.lam u)) (x::(ys ++ skip ++ xs)) =
      (supply ((eq.bind a).change σ) (x::(ys ++ xs))).map outputs
    rw [ConstructorLayer.supply_bind, subst, feed,
      TypedEquality.Normalization.inst0_subst_liftSub, ih _ ok]

/-- Only indices may change by a join. Even when J is universal, the
operation and every argument before the varying suffix must coincide. -/
inductive Same (J : Term n → Term n → Prop) : Nat → Term n → Term n → Prop where
  | fixed (f) : Same J 0 f f
  | compare {k : Nat} {f g x y} :
      Same J k f g → J x y → Same J (k+1) (.app f x) (.app g y)

variable {J : Term n → Term n → Prop}

theorem Same.apply {xs ys} (h : List.Forall₂ J xs ys) (g : Term n) :
    Same J ys.length (applyArgs g xs) (applyArgs g ys) := by
  suffices ∀ {k : Nat} {a b : Term n}, Same J k a b →
      Same J (k + ys.length) (applyArgs a xs) (applyArgs b ys) by
    simpa using this (Same.fixed g)
  induction h with
  | nil => exact fun p => p
  | cons h _ ih =>
    intro k a b prev
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, applyArgs_cons, applyArgs_cons]
    exact ih (.compare prev h)

theorem Same.decompose {f g : Term n} {ys : List (Term n)}
    (h : Same J ys.length f (applyArgs g ys)) :
    ∃ xs, List.Forall₂ J xs ys ∧ f = applyArgs g xs := by
  induction ys using List.reverseRecOn generalizing f with
  | nil =>
    cases h
    exact ⟨[], .nil, rfl⟩
  | append_singleton ys y ih =>
    rw [List.length_append, List.length_singleton, ConstructorLayer.more,
      applyArgs_cons, applyArgs_nil] at h
    cases h with
    | @compare _ a _ x _ prev endJoin =>
      obtain ⟨xs, all, rfl⟩ := ih prev
      exact ⟨xs ++ [x], List.rel_append all (.cons endJoin .nil), by simp [ConstructorLayer.more]⟩

open InductionPrinciple (Opened)
open ConstructorLayer (children)

theorem index_count {d : InductionArticle.Article} {qs : List Shape}
    {body op : Term n} {xs is jobs : List (Term n)}
    (ok : Opened d.name w qs body)
    (used : children d op qs body xs = some (is, jobs)) : is.length = w - d.params := by
  induction xs generalizing qs body jobs with
  | nil =>
    cases ok with
    | field => contradiction
    | target args count =>
      simp [children, spine_apply, spine] at used
      rw [← used.1, List.length_drop, count]
  | cons x xs ih =>
    cases ok with
    | target => contradiction
    | field _ rest =>
      simp [children, Option.bind_eq_some_iff] at used
      obtain ⟨_, recursed, _, _, rfl, _⟩ := used
      exact ih (rest.substitute (subst0 x)) recursed

theorem declared_count {q : Request} {row : Entry} {op body : Term n}
    {header fields is jobs : List (Term n)} (ok : Valid q.family)
    (width : InductionArticle.arity q.family.kind = some w)
    (p : row ∈ q.family.constructors) (h : header.length = headerSize q)
    (opened : InductionPrinciple.specialize (liftClosed row.body)
      (header.take q.family.params) = some body)
    (used : children q.family op row.printed body fields = some (is,jobs)) :
    is.length = w - q.family.params := by
  obtain ⟨w', recorded, _, _, _, entries⟩ := ok
  have same := Option.some.inj (width.symm.trans recorded)
  subst w'
  have raw := Opened.of_decl (entries row p).2
  have size : (header.take q.family.params).length = q.family.params := by
    unfold headerSize at h
    rw [List.length_take]
    omega
  have lifted : Opened q.family.name w
      (List.replicate (header.take q.family.params).length .data ++ row.printed)
      (liftClosed row.body : Term n) := by
    rw [size]
    simpa only [subst_renSub, liftClosed] using
      raw.substitute (renSub (Fin.elim0 : Ren 0 n))
  obtain ⟨_, found, ready⟩ := lifted.supply (header.take q.family.params)
  cases Option.some.inj (found.symm.trans opened)
  exact index_count ready used

end Mettapedia.Languages.MeTTa.Relay.EquationTemplate
