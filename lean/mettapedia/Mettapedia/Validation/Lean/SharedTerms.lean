module

public import Mettapedia.Languages.Lean.Spec.TelescopeBeta
public import Std.Data.HashMap

/-!
# Terms that share their parts

In memory a term is a graph of objects: a part that occurs twice is there once. But an operation that
walks it as a tree, a lift or a comparison, visits that part twice and writes two copies. Where each
step of a proof doubles a term, as `f x x` does, this grows exponentially.

Here every large term exists once. `Object e` is the term `e` with what its use needs: a number, a
bound for its free variables and one for its universe parameters, and the objects of its parts. A
`Table` finds the object of a node by its head and the numbers of its parts. So equal terms are one
object, and to compare them is to compare addresses.

An operation that goes through a term (`Walk`) remembers for each number and depth what it returned.
It visits a part once for every depth at which the part occurs, and not at all where it changes
nothing.

Numbers are not trusted. What a table and the memory of a walk hold are small theorems about objects,
`result = run depth source`, and one is used only if its source is the term at hand, which is again a
comparison of addresses. So every function returns its result with a proof of what it is, and no
invariant of the table is needed.

Small terms stay trees (`Term`): for them a table costs more than it saves.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.SharedTerms

open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

/-! ## Equality of objects -/

/-- Decide a pair of equalities, the second only if the first holds. -/
private def both {p q r : Prop} (hp : Decidable p) (hq : Unit → Decidable q) (parts : r ↔ p ∧ q) :
    Decidable r :=
  match hp with
  | isFalse no => isFalse fun e => no (parts.mp e).1
  | isTrue yes =>
    match hq () with
    | isFalse no => isFalse fun e => no (parts.mp e).2
    | isTrue yes' => isTrue (parts.mpr ⟨yes, yes'⟩)

/-- Equality of terms. An object equals itself without a look at its parts, so what two terms share
in memory costs nothing, however large its tree is. Two different objects of one table differ on a
single way down from the root. -/
@[instance_reducible] def sameTerm : (a b : Expr) → Decidable (a = b) := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .app f x, .app g y => both (sameTerm f g) (fun _ => sameTerm x y) (by simp)
    | .lam A x, .lam B y => both (sameTerm A B) (fun _ => sameTerm x y) (by simp)
    | .forallE A x, .forallE B y => both (sameTerm A B) (fun _ => sameTerm x y) (by simp)
    | .proj S i x, .proj T j y =>
      both (p := S = T ∧ i = j) inferInstance (fun _ => sameTerm x y) (by simp [and_assoc])
    | a, b => inferInstanceAs (Decidable (a = b))

attribute [local instance] sameTerm

/-- Do two scopes list the same terms? Two steps of one scope hold the same list. -/
def sameTerms {T : Type} (expr : T → Expr) : (Γ Δ : List T) → Decidable (Γ.map expr = Δ.map expr) :=
  fun Γ Δ =>
    match Γ, Δ with
    | [], [] => isTrue rfl
    | A :: Γ, B :: Δ => both (sameTerm (expr A) (expr B)) (fun _ => sameTerms expr Γ Δ) (by simp)
    | [], _ :: _ | _ :: _, [] => isFalse (by simp)

/-! ## Objects -/

/-- One more than the largest universe parameter of a level. -/
def levelBound : VLevel → Nat
  | .zero => 0
  | .succ l => levelBound l
  | .max a b | .imax a b => max (levelBound a) (levelBound b)
  | .param i => i + 1

theorem level_wf (l : VLevel) : l.WF (levelBound l) := by
  induction l with
  | zero => trivial
  | succ _ ih => exact ih
  | max _ _ iha ihb | imax _ _ iha ihb =>
    exact ⟨iha.mono (Nat.le_max_left ..), ihb.mono (Nat.le_max_right ..)⟩
  | param i => exact Nat.lt_succ_self i

def levelsBound : List VLevel → Nat
  | [] => 0
  | l :: ls => max (levelBound l) (levelsBound ls)

theorem levels_wf (ls : List VLevel) : ∀ l ∈ ls, l.WF (levelsBound ls) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro m h
    rcases List.mem_cons.mp h with rfl | h
    · exact (level_wf m).mono (Nat.le_max_left ..)
    · exact (ih m h).mono (Nat.le_max_right ..)

/-- What is known of a term. The number 0 stands for none. -/
structure Data (e : Expr) where
  number : Nat
  /-- The free variables are below this. -/
  loose : Nat
  closed : e.ClosedN loose
  /-- The universe parameters are below this. -/
  levels : Nat
  levelled : e.LevelWF levels

/-- The object of a term. A leaf has no parts that are terms. -/
inductive Object : Expr → Type where
  | leaf {e : Expr} (data : Data e) : Object e
  | app {f a : Expr} (data : Data (.app f a)) (left : Object f) (right : Object a) : Object (.app f a)
  | lam {A b : Expr} (data : Data (.lam A b)) (domain : Object A) (body : Object b) :
      Object (.lam A b)
  | forallE {A b : Expr} (data : Data (.forallE A b)) (domain : Object A) (body : Object b) :
      Object (.forallE A b)
  | letE {A v b : Expr} (data : Data (.letE A v b)) (type : Object A) (value : Object v)
      (body : Object b) : Object (.letE A v b)
  | proj {S : Lean.Name} {i : Nat} {s : Expr} (data : Data (.proj S i s)) (arg : Object s) :
      Object (.proj S i s)

def Object.data {e : Expr} : Object e → Data e
  | .leaf d | .app d _ _ | .lam d _ _ | .forallE d _ _ | .letE d _ _ _ | .proj d _ => d

/-- A term of the table. -/
structure Interned where
  expr : Expr
  object : Object expr

def Interned.data (t : Interned) : Data t.expr := t.object.data

/-! ## The table -/

private def hashLevel : VLevel → UInt64
  | .zero => 11
  | .succ l => mixHash 13 (hashLevel l)
  | .max a b => mixHash 17 (mixHash (hashLevel a) (hashLevel b))
  | .imax a b => mixHash 19 (mixHash (hashLevel a) (hashLevel b))
  | .param i => mixHash 23 (hash i)

private local instance : Hashable VLevel := ⟨hashLevel⟩

/-- The head of a term with the numbers of its parts. -/
inductive Node where
  | bvar (i : Nat)
  | sort (l : VLevel)
  | const (c : Lean.Name) (ls : List VLevel)
  | lit (l : Lean.Literal)
  | app (f a : Nat)
  | lam (A b : Nat)
  | forallE (A b : Nat)
  | letE (A v b : Nat)
  | proj (S : Lean.Name) (i s : Nat)
  deriving BEq, Hashable

/-- A tree that is stored elsewhere, with its object. -/
structure Kept where
  source : Expr
  term : Interned
  same : term.expr = source

structure Table where
  terms : Std.HashMap Node Interned := {}
  /-- The objects of the types and values of constants. -/
  kept : Std.HashMap (Lean.Name × Nat) Kept := {}

abbrev WithTable := StateM Table

namespace Interned

/-- A term of the table that is `e`. -/
abbrev Is (e : Expr) := { t : Interned // t.expr = e }

/-- The object of `e` in the table. If there is none, it is made by `object`, with the next number. -/
@[inline] private def enter (node : Node) (e : Expr) (object : Nat → Object e) : WithTable (Is e) :=
  fun table =>
    let new := fun (_ : Unit) =>
      let t : Interned := ⟨e, object (table.terms.size + 1)⟩
      ((⟨t, rfl⟩ : Is e), { table with terms := table.terms.insert node t })
    match table.terms[node]? with
    | some t => if same : t.expr = e then (⟨t, same⟩, table) else new ()
    | none => new ()

def bvar (i : Nat) : WithTable (Is (.bvar i)) :=
  enter (.bvar i) _ fun n => .leaf ⟨n, i + 1, Nat.lt_succ_self i, 0, trivial⟩

def sort (l : VLevel) : WithTable (Is (.sort l)) :=
  enter (.sort l) _ fun n => .leaf ⟨n, 0, trivial, levelBound l, level_wf l⟩

def const (c : Lean.Name) (ls : List VLevel) : WithTable (Is (.const c ls)) :=
  enter (.const c ls) _ fun n => .leaf ⟨n, 0, trivial, levelsBound ls, levels_wf ls⟩

def lit (l : Lean.Literal) : WithTable (Is (.lit l)) :=
  enter (.lit l) _ fun n => .leaf ⟨n, 0, trivial, 0, trivial⟩

section Parts

variable {e : Expr} {m n : Nat}

private theorem closedL (h : e.ClosedN m) : e.ClosedN (max m n) := h.mono (Nat.le_max_left ..)
private theorem closedR (h : e.ClosedN n) : e.ClosedN (max m n) := h.mono (Nat.le_max_right ..)
private theorem closedIn (h : e.ClosedN n) : e.ClosedN (max m (n - 1) + 1) := h.mono (by omega)
private theorem levelL (h : e.LevelWF m) : e.LevelWF (max m n) := h.mono (Nat.le_max_left ..)
private theorem levelR (h : e.LevelWF n) : e.LevelWF (max m n) := h.mono (Nat.le_max_right ..)

end Parts

def app (f a : Interned) : WithTable (Is (.app f.expr a.expr)) :=
  let f' := f.data; let a' := a.data
  enter (.app f'.number a'.number) _ fun n => .app
    ⟨n, max f'.loose a'.loose, ⟨closedL f'.closed, closedR a'.closed⟩,
      max f'.levels a'.levels, ⟨levelL f'.levelled, levelR a'.levelled⟩⟩ f.object a.object

def lam (A b : Interned) : WithTable (Is (.lam A.expr b.expr)) :=
  let A' := A.data; let b' := b.data
  enter (.lam A'.number b'.number) _ fun n => .lam
    ⟨n, max A'.loose (b'.loose - 1), ⟨closedL A'.closed, closedIn b'.closed⟩,
      max A'.levels b'.levels, ⟨levelL A'.levelled, levelR b'.levelled⟩⟩ A.object b.object

def forallE (A b : Interned) : WithTable (Is (.forallE A.expr b.expr)) :=
  let A' := A.data; let b' := b.data
  enter (.forallE A'.number b'.number) _ fun n => .forallE
    ⟨n, max A'.loose (b'.loose - 1), ⟨closedL A'.closed, closedIn b'.closed⟩,
      max A'.levels b'.levels, ⟨levelL A'.levelled, levelR b'.levelled⟩⟩ A.object b.object

def letE (A v b : Interned) : WithTable (Is (.letE A.expr v.expr b.expr)) :=
  let A' := A.data; let v' := v.data; let b' := b.data
  enter (.letE A'.number v'.number b'.number) _ fun n => .letE
    ⟨n, max (max A'.loose v'.loose) (b'.loose - 1),
      ⟨closedL (closedL A'.closed), closedL (closedR v'.closed), closedIn b'.closed⟩,
      max (max A'.levels v'.levels) b'.levels,
      ⟨levelL (levelL A'.levelled), levelL (levelR v'.levelled), levelR b'.levelled⟩⟩
    A.object v.object b.object

def proj (S : Lean.Name) (i : Nat) (arg : Interned) : WithTable (Is (.proj S i arg.expr)) :=
  let arg' := arg.data
  enter (.proj S i arg'.number) _ fun n => .proj
    ⟨n, arg'.loose, arg'.closed, arg'.levels, arg'.levelled⟩ arg.object

/-- The object of a tree. This walks the tree. -/
def intern : (e : Expr) → WithTable (Is e)
  | .bvar i => bvar i
  | .sort l => sort l
  | .const c ls => const c ls
  | .lit l => lit l
  | .app f a => do
    let ⟨f', hf⟩ ← intern f; let ⟨a', ha⟩ ← intern a
    let ⟨t, ht⟩ ← app f' a'
    return ⟨t, by rw [ht, hf, ha]⟩
  | .lam A b => do
    let ⟨A', hA⟩ ← intern A; let ⟨b', hb⟩ ← intern b
    let ⟨t, ht⟩ ← lam A' b'
    return ⟨t, by rw [ht, hA, hb]⟩
  | .forallE A b => do
    let ⟨A', hA⟩ ← intern A; let ⟨b', hb⟩ ← intern b
    let ⟨t, ht⟩ ← forallE A' b'
    return ⟨t, by rw [ht, hA, hb]⟩
  | .letE A v b => do
    let ⟨A', hA⟩ ← intern A; let ⟨v', hv⟩ ← intern v; let ⟨b', hb⟩ ← intern b
    let ⟨t, ht⟩ ← letE A' v' b'
    return ⟨t, by rw [ht, hA, hv, hb]⟩
  | .proj S i arg => do
    let ⟨arg', h⟩ ← intern arg
    let ⟨t, ht⟩ ← proj S i arg'
    return ⟨t, by rw [ht, h]⟩

/-- The object of a tree that is stored under the name `key`. Its tree is walked once. -/
def keep (key : Lean.Name × Nat) (e : Expr) : WithTable (Is e) := do
  if let some kept := (← get).kept[key]? then
    if same : kept.source = e then return ⟨kept.term, by rw [kept.same, same]⟩
  let ⟨t, ht⟩ ← intern e
  modify fun table => { table with kept := table.kept.insert key ⟨e, t, ht⟩ }
  return ⟨t, ht⟩

/-! ## Operations that go through a term -/

/-- An operation that goes through a term and changes leaves only. `depth` counts what the operation
wants to know of the binders above: it is `under depth` below one more. -/
structure Walk where
  run : Nat → Expr → Expr
  under : Nat → Nat
  app : ∀ j f a, run j (.app f a) = .app (run j f) (run j a)
  lam : ∀ j A b, run j (.lam A b) = .lam (run j A) (run (under j) b)
  forallE : ∀ j A b, run j (.forallE A b) = .forallE (run j A) (run (under j) b)
  letE : ∀ j A v b, run j (.letE A v b) = .letE (run j A) (run j v) (run (under j) b)
  proj : ∀ j S i s, run j (.proj S i s) = .proj S i (run j s)
  /-- Does it leave a term as it is? -/
  keeps : ∀ (j : Nat) {e : Expr} (_ : Data e), Option (PLift (run j e = e))
  leaf : ∀ (j : Nat) (e : Expr), WithTable (Is (run j e))

/-- What an operation returned for a term at a depth. -/
structure Walk.Fact (op : Walk) where
  source : Expr
  depth : Nat
  result : Interned
  holds : result.expr = op.run depth source

abbrev Walk.Memory (op : Walk) := Std.HashMap (Nat × Nat) op.Fact

/-- Go through a term. A part is visited once for every depth at which it occurs. -/
def Walk.go (op : Walk) : {e : Expr} → Object e → (j : Nat) →
    StateT op.Memory WithTable (Is (op.run j e))
  | e, t@(.leaf d), j => visit t d j (op.leaf j e)
  | _, t@(.app d f a), j => visit t d j do
    let ⟨f', hf⟩ ← go op f j; let ⟨a', ha⟩ ← go op a j
    let ⟨r, hr⟩ ← Interned.app f' a'
    return ⟨r, by rw [hr, hf, ha, op.app]⟩
  | _, t@(.lam d A b), j => visit t d j do
    let ⟨A', hA⟩ ← go op A j; let ⟨b', hb⟩ ← go op b (op.under j)
    let ⟨r, hr⟩ ← Interned.lam A' b'
    return ⟨r, by rw [hr, hA, hb, op.lam]⟩
  | _, t@(.forallE d A b), j => visit t d j do
    let ⟨A', hA⟩ ← go op A j; let ⟨b', hb⟩ ← go op b (op.under j)
    let ⟨r, hr⟩ ← Interned.forallE A' b'
    return ⟨r, by rw [hr, hA, hb, op.forallE]⟩
  | _, t@(.letE d A v b), j => visit t d j do
    let ⟨A', hA⟩ ← go op A j; let ⟨v', hv⟩ ← go op v j; let ⟨b', hb⟩ ← go op b (op.under j)
    let ⟨r, hr⟩ ← Interned.letE A' v' b'
    return ⟨r, by rw [hr, hA, hv, hb, op.letE]⟩
  | .proj S i _, t@(.proj d arg), j => visit t d j do
    let ⟨arg', h⟩ ← go op arg j
    let ⟨r, hr⟩ ← Interned.proj S i arg'
    return ⟨r, by rw [hr, h, op.proj]⟩
where
  @[inline] visit {e : Expr} (t : Object e) (d : Data e) (j : Nat)
      (compute : StateT op.Memory WithTable (Is (op.run j e))) :
      StateT op.Memory WithTable (Is (op.run j e)) := do
    if let some ⟨same⟩ := op.keeps j d then return ⟨⟨e, t⟩, same.symm⟩
    match (← get)[(d.number, j)]? with
    | some fact =>
      if known : fact.source = e ∧ fact.depth = j then
        return ⟨fact.result, by rw [fact.holds, known.1, known.2]⟩
      else compute
    | none =>
      let ⟨result, holds⟩ ← compute
      modify fun memory => memory.insert (d.number, j) ⟨e, j, result, holds⟩
      return ⟨result, holds⟩

def Walk.apply (op : Walk) (t : Interned) (j : Nat := 0) : WithTable (Is (op.run j t.expr)) := do
  if let some ⟨same⟩ := op.keeps j t.data then return ⟨t, same.symm⟩
  return (← (op.go t.object j).run {}).1

/-- A lift by `n`. -/
def liftBy (n : Nat) : Walk where
  run j e := e.liftN n j
  under := (· + 1)
  app _ _ _ := rfl
  lam _ _ _ := rfl
  forallE _ _ _ := rfl
  letE _ _ _ _ := rfl
  proj _ _ _ _ := rfl
  keeps j _ d := if below : d.loose ≤ j then some ⟨d.closed.liftN_eq below⟩ else none
  leaf j e := intern (e.liftN n j)

def lift (t : Interned) (n : Nat) (j : Nat := 0) : WithTable (Is (t.expr.liftN n j)) :=
  (liftBy n).apply t j

theorem substAll_keeps {e : Expr} {n : Nat} (closed : e.ClosedN n) (σ : List Expr) (k : Nat)
    {j : Nat} (below : n ≤ j) : e.substAll σ k j = e := by
  induction e generalizing n j with
  | bvar i =>
    have : i < j := Nat.lt_of_lt_of_le closed below
    simp [Expr.substAll, this]
  | sort | const | lit => rfl
  | app f a ihf iha => simp only [Expr.substAll, ihf closed.1 below, iha closed.2 below]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.substAll, ihA closed.1 below, ihb closed.2 (Nat.succ_le_succ below)]
  | letE A v b ihA ihv ihb =>
    simp only [Expr.substAll, ihA closed.1 below, ihv closed.2.1 below,
      ihb closed.2.2 (Nat.succ_le_succ below)]
  | proj _ _ s ihs => simp only [Expr.substAll, ihs closed below]

/-- The terms `σ` for the variables from the depth on, and a lift by `k` for those beyond. -/
def substitution (σ : List Interned) (k : Nat) : Walk where
  run j e := e.substAll (σ.map Interned.expr) k j
  under := (· + 1)
  app _ _ _ := rfl
  lam _ _ _ := rfl
  forallE _ _ _ := rfl
  letE _ _ _ _ := rfl
  proj _ _ _ _ := rfl
  keeps j _ d := if below : d.loose ≤ j then some ⟨substAll_keeps d.closed _ k below⟩ else none
  leaf j
    | .bvar i =>
      if inside : i < j then do
        let ⟨t, ht⟩ ← bvar i
        return ⟨t, by rw [ht, Expr.substAll_bvar, ite_eq_left inside]⟩
      else
        match found : σ[i - j]? with
        | some a => do
          let ⟨t, ht⟩ ← a.lift j
          return ⟨t, by rw [ht, Expr.substAll_bvar, ite_eq_right inside, List.getElem?_map, found]; rfl⟩
        | none => do
          let ⟨t, ht⟩ ← bvar (i - σ.length + k)
          return ⟨t, by
            rw [ht, Expr.substAll_bvar, ite_eq_right inside, List.getElem?_map, found, List.length_map]; rfl⟩
    | e => intern (e.substAll (σ.map Interned.expr) k j)

def substAll (t : Interned) (σ : List Interned) (k : Nat) :
    WithTable (Is (t.expr.substAll (σ.map Interned.expr) k)) := (substitution σ k).apply t

theorem level_keeps {l : VLevel} (none : l.WF 0) (ls : List VLevel) : l.inst ls = l := by
  induction l with
  | zero => rfl
  | succ _ ih => simp only [VLevel.inst, ih none]
  | max _ _ iha ihb | imax _ _ iha ihb => simp only [VLevel.inst, iha none.1, ihb none.2]
  | param i => exact absurd none (Nat.not_lt_zero i)

theorem instL_keeps {e : Expr} (none : e.LevelWF 0) (ls : List VLevel) : e.instL ls = e := by
  induction e with
  | bvar | lit => rfl
  | sort l => simp only [Expr.instL, level_keeps none]
  | const c us =>
    rw [Expr.instL, (List.map_congr_left fun l hl => level_keeps (none l hl) ls :
      us.map (VLevel.inst ls) = us.map id), List.map_id]
  | app f a ihf iha => simp only [Expr.instL, ihf none.1, iha none.2]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [Expr.instL, ihA none.1, ihb none.2]
  | letE A v b ihA ihv ihb => simp only [Expr.instL, ihA none.1, ihv none.2.1, ihb none.2.2]
  | proj _ _ s ihs => simp only [Expr.instL, ihs none]

/-- The levels `ls` for the universe parameters. Binders do not matter. -/
def levelInstantiation (ls : List VLevel) : Walk where
  run _ e := e.instL ls
  under j := j
  app _ _ _ := rfl
  lam _ _ _ := rfl
  forallE _ _ _ := rfl
  letE _ _ _ _ := rfl
  proj _ _ _ _ := rfl
  keeps _ _ d :=
    if without : d.levels = 0 then some ⟨instL_keeps (without ▸ d.levelled) ls⟩ else none
  leaf _ e := intern (e.instL ls)

def instL (t : Interned) (ls : List VLevel) : WithTable (Is (t.expr.instL ls)) :=
  (levelInstantiation ls).apply t

end Interned

open Interned (substAll_keeps instL_keeps)

/-! ## Small terms are trees

The table costs a look-up for every node. Most terms of a proof are small, and for them it saves nothing:
to walk a few nodes costs less. So a term with at most `smallSize` nodes stays a tree, and it is entered
in the table when it becomes a part of a larger one. The kernel can evaluate what is done with trees. -/

def smallSize : Nat := 1024

/-- A term: a tree with its number of nodes, or more of them than it has, or a term of the table. -/
inductive Term where
  | tree (expr : Expr) (size : Nat)
  | interned (term : Interned)

namespace Term

def expr : Term → Expr
  | .tree e _ => e
  | .interned t => t.expr

end Term

/-- A term that is `e`. -/
abbrev Is (e : Expr) := { t : Term // t.expr = e }

/-- What is left of `fuel` nodes after the tree was counted, if it has no more. -/
def count : Expr → (fuel : Nat) → Option Nat
  | _, 0 => none
  | .bvar _, n + 1 | .sort _, n + 1 | .const _ _, n + 1 | .lit _, n + 1 => some n
  | .app f a, n + 1 => do count a (← count f n)
  | .lam A b, n + 1 | .forallE A b, n + 1 => do count b (← count A n)
  | .letE A v b, n + 1 => do count b (← count v (← count A n))
  | .proj _ _ s, n + 1 => count s n

/-- The term of a tree. A large one is walked and entered in the table. -/
def intern (e : Expr) : WithTable (Is e) :=
  match count e smallSize with
  | some left => return ⟨.tree e (smallSize - left), rfl⟩
  | none => do let ⟨t, ht⟩ ← Interned.intern e; return ⟨.interned t, ht⟩

/-- The term of a tree that may be one of the terms `known`. -/
def internAmong (known : List Term) (e : Expr) : WithTable (Is e) :=
  match known with
  | [] => intern e
  | t :: known => if same : t.expr = e then return ⟨t, same⟩ else internAmong known e

/-- The terms of a scope. -/
def internAll : (Γ : List Expr) → WithTable { Δ : List Term // Δ.map Term.expr = Γ }
  | [] => return ⟨[], rfl⟩
  | A :: Γ => do
    let ⟨A', hA⟩ ← intern A
    let ⟨Δ, same⟩ ← internAll Γ
    return ⟨A' :: Δ, by rw [List.map_cons, hA, same]⟩

namespace Term

def entered : (t : Term) → WithTable (Interned.Is t.expr)
  | .tree e _ => Interned.intern e
  | .interned t => return ⟨t, rfl⟩

def allEntered : (ts : List Term) →
    WithTable { us : List Interned // us.map Interned.expr = ts.map Term.expr }
  | [] => return ⟨[], rfl⟩
  | t :: ts => do
    let ⟨u, hu⟩ ← t.entered
    let ⟨us, same⟩ ← allEntered ts
    return ⟨u :: us, by rw [List.map_cons, List.map_cons, hu, same]⟩

/-- The domain and the body of a product. -/
def product? (t : Term) : Option { parts : Term × Term // t.expr = .forallE parts.1.expr parts.2.expr } :=
  match t with
  | .tree (.forallE A b) n => some ⟨(.tree A n, .tree b n), rfl⟩
  | .interned ⟨_, .forallE _ A b⟩ => some ⟨(.interned ⟨_, A⟩, .interned ⟨_, b⟩), rfl⟩
  | _ => none

/-- The level of a sort. -/
def level? (t : Term) : Option { l : VLevel // t.expr = .sort l } :=
  match t with
  | .tree (.sort l) _ => some ⟨l, rfl⟩
  | .interned ⟨.sort l, _⟩ => some ⟨l, rfl⟩
  | _ => none

/-- Does the term mention the first `u` universe parameters only? -/
def levelled (u : Nat) : (t : Term) → Option (PLift (t.expr.LevelWF u))
  | .tree e _ => if few : e.LevelWF u then some ⟨few⟩ else none
  | .interned t => if few : t.data.levels ≤ u then some ⟨t.data.levelled.mono few⟩ else none

end Term

@[inline] def bvar (i : Nat) : WithTable (Is (.bvar i)) := return ⟨.tree (.bvar i) 1, rfl⟩
@[inline] def sort (l : VLevel) : WithTable (Is (.sort l)) := return ⟨.tree (.sort l) 1, rfl⟩
@[inline] def const (c : Lean.Name) (ls : List VLevel) : WithTable (Is (.const c ls)) :=
  return ⟨.tree (.const c ls) 1, rfl⟩

/-- A node with two parts: a tree, if it stays small. -/
@[inline] private def node (make : Expr → Expr → Expr)
    (enter : (a b : Interned) → WithTable (Interned.Is (make a.expr b.expr))) (a b : Term) :
    WithTable (Is (make a.expr b.expr)) :=
  match a, b with
  | .tree x m, .tree y n =>
    if m + n < smallSize then return ⟨.tree (make x y) (m + n + 1), rfl⟩
    else large (.tree x m) (.tree y n)
  | a, b => large a b
where
  large (a b : Term) : WithTable (Is (make a.expr b.expr)) := do
    let ⟨a', ha⟩ ← a.entered
    let ⟨b', hb⟩ ← b.entered
    let ⟨t, ht⟩ ← enter a' b'
    return ⟨.interned t, by rw [Term.expr, ht, ha, hb]⟩

def app (f a : Term) : WithTable (Is (.app f.expr a.expr)) := node .app Interned.app f a
def lam (A b : Term) : WithTable (Is (.lam A.expr b.expr)) := node .lam Interned.lam A b
def forallE (A b : Term) : WithTable (Is (.forallE A.expr b.expr)) :=
  node .forallE Interned.forallE A b

def proj (S : Lean.Name) (i : Nat) (arg : Term) : WithTable (Is (.proj S i arg.expr)) :=
  match arg with
  | .tree e size =>
    if size < smallSize then return ⟨.tree (.proj S i e) (size + 1), rfl⟩
    else do
      let ⟨arg', h⟩ ← Interned.intern e
      let ⟨t, ht⟩ ← Interned.proj S i arg'
      return ⟨.interned t, ht.trans (congrArg (Expr.proj S i) h)⟩
  | .interned arg => do let ⟨t, ht⟩ ← Interned.proj S i arg; return ⟨.interned t, ht⟩

instance decClosedN : ∀ (e : Expr) (k : Nat), Decidable (e.ClosedN k)
  | .bvar i, k => inferInstanceAs (Decidable (i < k))
  | .sort _, _ | .const _ _, _ | .lit _, _ => .isTrue trivial
  | .app f a, k => @instDecidableAnd _ _ (decClosedN f k) (decClosedN a k)
  | .lam A b, k | .forallE A b, k => @instDecidableAnd _ _ (decClosedN A k) (decClosedN b (k + 1))
  | .letE A v b, k =>
    @instDecidableAnd _ _ (decClosedN A k) (@instDecidableAnd _ _ (decClosedN v k) (decClosedN b (k + 1)))
  | .proj _ _ s, k => decClosedN s k

/-- A lift by `n`. -/
def lift (n : Nat) (t : Term) : WithTable (Is (t.expr.liftN n)) :=
  match t with
  | .tree e size =>
    if closed : e.ClosedN 0 then return ⟨.tree e size, (closed.liftN_eq (Nat.le_refl 0)).symm⟩
    else return ⟨.tree (e.liftN n) size, rfl⟩
  | .interned t => do let ⟨r, hr⟩ ← t.lift n; return ⟨.interned r, hr⟩

private def substAllEntered (t : Term) (σ : List Term) (k : Nat) :
    WithTable (Is (t.expr.substAll (σ.map Term.expr) k)) := do
  let ⟨t', ht⟩ ← t.entered
  if closed : t'.data.loose ≤ 0 then
    return ⟨t, (substAll_keeps (ht ▸ t'.data.closed) _ k closed).symm⟩
  let ⟨τ, same⟩ ← Term.allEntered σ
  let ⟨r, hr⟩ ← t'.substAll τ k
  return ⟨.interned r, by rw [Term.expr, hr, ht, same]⟩

/-- The terms `σ` for the innermost variables, and a lift by `k` for those beyond. -/
def substAll (t : Term) (σ : List Term) (k : Nat) :
    WithTable (Is (t.expr.substAll (σ.map Term.expr) k)) :=
  match t with
  | .tree e size =>
    if closed : e.ClosedN 0 then
      return ⟨.tree e size, (substAll_keeps closed _ k (Nat.le_refl 0)).symm⟩
    else if σ.all (· matches .tree ..) then intern (e.substAll (σ.map Term.expr) k)
    else substAllEntered (.tree e size) σ k
  | .interned t => substAllEntered (.interned t) σ k

/-- The term `a` for the innermost variable. -/
def inst (t a : Term) : WithTable (Is (t.expr.inst a.expr)) := do
  let ⟨r, hr⟩ ← substAll t [a] 0
  return ⟨r, by
    rw [hr, List.map_singleton, Expr.substAll_cons, Expr.substAll_nil, Expr.liftN_zero]⟩

/-- A stored tree at levels. `key` names it, so that a large one is entered in the table once. -/
def atLevels (key : Lean.Name × Nat) (e : Expr) (ls : List VLevel) : WithTable (Is (e.instL ls)) :=
  match count e smallSize with
  | some left =>
    if without : e.LevelWF 0 then return ⟨.tree e (smallSize - left), (instL_keeps without ls).symm⟩
    else return ⟨.tree (e.instL ls) (smallSize - left), rfl⟩
  | none => do
    let ⟨t, ht⟩ ← Interned.keep key e
    let ⟨r, hr⟩ ← t.instL ls
    return ⟨.interned r, by rw [Term.expr, hr, ht]⟩

/-! ## Functions and applications of several arguments -/

def appN : (f : Term) → (as : List Term) → WithTable (Is (f.expr.appN (as.map Term.expr)))
  | f, [] => return ⟨f, rfl⟩
  | f, a :: as => do
    let ⟨g, hg⟩ ← app f a
    let ⟨t, ht⟩ ← appN g as
    return ⟨t, by rw [ht, hg]; rfl⟩

def lamTel : (As : List Term) → (b : Term) →
    WithTable (Is (Expr.lamTel (As.map Term.expr) b.expr))
  | [], b => return ⟨b, rfl⟩
  | A :: As, b => do
    let ⟨f, hf⟩ ← lamTel As b
    let ⟨t, ht⟩ ← lam A f
    return ⟨t, by rw [ht, hf]; rfl⟩

end Mettapedia.Validation.Lean.SharedTerms
