module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# The runtime's listing of terms and one-hole contexts

The contextual separation service of the runtime searches experiments whose contexts it lists by
size. This file states that listing as functions on the terms it builds, read clause by clause from
the service's definition; each definition names the clause it transcribes. A nondeterministic
clause becomes a list of its answers in the order the runtime produces them, which matters for one
clause only: a bag lists its elements in non-increasing order of size and of position in the
listing of that size.

* **Terms** (`Term`): the hole, a bound name of a level `vD`, a constructor applied to arguments,
  a binder `(vD. body)`, and a collection argument `((HashBag e) …)` or `((Vec e) …)`.
* **Terms by size** (`terms`): size one lists the bound names of the sort, the constants and the
  empty collections the declared laws allow (`atoms`); a larger size lists a constructor over its
  arguments, or a collection constructor over elements the declared laws allow (`compound`). A
  constructor node counts one, a binder counts nothing.
* **Contexts by size** (`contextIn`): a context is a frame plugged with a context of the frame's
  slot sort; a frame is one constructor slot holding the hole, with the other arguments listed
  (`frames`, `slotFrames`).
* **The laws a collection constructor obeys** (`policyOf`) are read as the runtime's semantics
  reads them (`algebraOf`, from `gslt:algebra-of` of the runtime's clause library): a declared
  flattening or unit counts when the constructor's one parameter is a collection of its own sort
  and the unit is a declared constant of that sort.

Every nested listing is at a smaller size. The definitions recurse on a fuel bound, and enough fuel
gives the same answer as any more (`listing_stable`, `contextsUpTo_stable`), so the listing obeys
the runtime's own equations (`terms_succ_succ`, `contextIn_succ`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Listing

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- **The terms the listing builds**: the hole `HOLE`, the bound name `vD` of level `D`, a
constructor applied to its arguments `("label" args …)`, a binder `(vD. body)`, and a collection
argument `((HashBag e) elements …)` or `((Vec e) elements …)`. -/
inductive Term where
  | hole : Term
  | var (level : Nat) : Term
  | node (label : String) (args : List Term) : Term
  | bind (level : Nat) (body : Term) : Term
  | coll (kind : CollType) (element : String) (elements : List Term) : Term
deriving Repr

mutual

/-- Equality of terms is decidable (`Term` is nested, so it is defined by hand). -/
def Term.decEq : (a b : Term) → Decidable (a = b)
  | .hole, .hole => isTrue rfl
  | .var a, .var b =>
      if h : a = b then isTrue (by subst h; rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .node a as, .node b bs =>
      if h : a = b then
        match Term.decEqList as bs with
        | isTrue same => isTrue (by subst h; subst same; rfl)
        | isFalse other => isFalse (by intro e; cases e; exact other rfl)
      else isFalse (by intro e; cases e; exact h rfl)
  | .bind a x, .bind b y =>
      if h : a = b then
        match Term.decEq x y with
        | isTrue same => isTrue (by subst h; subst same; rfl)
        | isFalse other => isFalse (by intro e; cases e; exact other rfl)
      else isFalse (by intro e; cases e; exact h rfl)
  | .coll k a xs, .coll l b ys =>
      if h : k = l ∧ a = b then
        match Term.decEqList xs ys with
        | isTrue same => isTrue (by obtain ⟨rfl, rfl⟩ := h; subst same; rfl)
        | isFalse other => isFalse (by intro e; cases e; exact other rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .hole, .var _ | .hole, .node _ _ | .hole, .bind _ _ | .hole, .coll _ _ _
  | .var _, .hole | .var _, .node _ _ | .var _, .bind _ _ | .var _, .coll _ _ _
  | .node _ _, .hole | .node _ _, .var _ | .node _ _, .bind _ _ | .node _ _, .coll _ _ _
  | .bind _ _, .hole | .bind _ _, .var _ | .bind _ _, .node _ _ | .bind _ _, .coll _ _ _
  | .coll _ _ _, .hole | .coll _ _ _, .var _ | .coll _ _ _, .node _ _
  | .coll _ _ _, .bind _ _ => isFalse (by intro e; cases e)

/-- Equality of lists of terms is decidable. -/
def Term.decEqList : (as bs : List Term) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
      match Term.decEq a b, Term.decEqList as bs with
      | isTrue h, isTrue t => isTrue (by subst h; subst t; rfl)
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)

end

instance : DecidableEq Term := Term.decEq

/-- A scope: the names bound above a position, innermost first, each with its level and sort. -/
abbrev Scope := List (Nat × String)

/-! ## Helpers -/

/-- `cs:upto k`: `k, k - 1, …, 1`. -/
def upto : Nat → List Nat
  | 0 => []
  | k + 1 => (k + 1) :: upto k

/-- `cs:parts total k`: the compositions of `total` into `k` positive parts. -/
def parts (total : Nat) : Nat → List (List Nat)
  | 0 => if total = 0 then [[]] else []
  | k + 1 => (upto (total - k)).flatMap fun n => (parts (total - n) k).map (n :: ·)

/-- `cs:bound-of scope sort`: the bound names of a sort, innermost first. -/
def boundOf (scope : Scope) (sort : String) : List Term :=
  scope.filterMap fun entry => if entry.2 = sort then some (.var entry.1) else none

/-- `cs:tele-scope d froms scope`: the scope inside the binders of a telescope opened at depth
`d`. -/
def teleScope : Nat → List String → Scope → Scope
  | _, [], scope => scope
  | d, sort :: rest, scope => teleScope (d + 1) rest ((d, sort) :: scope)

/-- `cs:tele-wrap d froms body`: the binders of a telescope opened at depth `d` around a body. -/
def teleWrap : Nat → List String → Term → Term
  | _, [], body => body
  | d, _ :: rest, body => .bind d (teleWrap (d + 1) rest body)

/-- `cs:telescope type`: an arrow chain over base sorts, read as its binder sorts and its body
sort. -/
def telescope : TypeExpr → Option (List String × String)
  | .arrow (.base a) (.base b) => some ([a], b)
  | .arrow (.base a) rest => (telescope rest).map fun slot => (a :: slot.1, slot.2)
  | _ => none

/-- `cs:binder-slot type`: a binder slot declared with a base sort binds one name of that sort in
a body of that sort; any other slot type is read as a telescope. -/
def binderSlot : TypeExpr → Option (List String × String)
  | .base sort => some ([sort], sort)
  | type => telescope type

/-- `cs:collection params`: a constructor whose only parameter is a collection of a base sort. -/
def collectionOf : List TermParam → Option (CollType × String)
  | [.simple _ (.collection kind (.base element))] => some (kind, element)
  | _ => none

/-- `(policy LABEL UNIT FLATTEN)`: the declared laws a collection constructor's listing obeys. -/
structure Policy where
  label : Option String
  unit : Option String
  flat : Bool
deriving Repr, DecidableEq

/-- `gslt:unit-declared category unit terms`: no unit, or a declared constant of the category
(`gslt:has-nullary`). -/
def unitDeclared (rules : List GrammarRule) (category : String) : Option String → Bool
  | none => true
  | some label => rules.any fun rule =>
      rule.label == label && rule.category == category && rule.params.isEmpty

/-- `gslt:algebra-of terms rule`: the declared algebra of a constructor as the runtime's semantics
reads it, when its one parameter is a collection of its own sort and its unit is declared;
otherwise the constructor has no laws (`gslt:rule-laws`). -/
def algebraOf (rules : List GrammarRule) (rule : GrammarRule) : Option CollectionAlgebra :=
  match rule.algebra?, rule.params with
  | some algebra, [.simple _ (.collection _ (.base element))] =>
      if element = rule.category ∧ unitDeclared rules rule.category algebra.unit = true then
        some algebra
      else none
  | _, _ => none

/-- `cs:policy rules rule`: the laws of a collection constructor, read by `gslt:algebra-of`. -/
def policyOf (rules : List GrammarRule) (rule : GrammarRule) : Policy :=
  match algebraOf rules rule with
  | some algebra => ⟨some rule.label, algebra.unit, algebra.flatten⟩
  | none => ⟨some rule.label, none, false⟩

/-- `cs:lawless`: the policy of a collection argument. -/
def lawless : Policy := ⟨none, none, false⟩

/-- `cs:allowed t policy`: an element is not the unit, and under flattening it is not the
constructor itself. -/
def allowed (policy : Policy) : Term → Bool
  | .node head args =>
      !(args.isEmpty && policy.unit == some head) && !(policy.flat && policy.label == some head)
  | _ => true

/-- `cs:count-ok elements policy`: no empty collection when there is a unit, no single element
under flattening. -/
def countOk (policy : Policy) : List Term → Bool
  | [] => policy.unit.isNone
  | [_] => !policy.flat
  | _ :: _ :: _ => true

/-- `cs:remainder-ok rest policy`: under flattening a collection frame keeps an element beside the
hole. -/
def remainderOk (policy : Policy) (rest : List Term) : Bool :=
  !policy.flat || !rest.isEmpty

/-- `cs:pick list i limit`: the elements from position `i` on, each with its position, while the
position is within the limit when there is one. -/
def pick (limit : Option Nat) : Nat → List Term → List (Term × Nat)
  | _, [] => []
  | i, t :: ts => if limit.all (i ≤ ·) then (t, i) :: pick limit (i + 1) ts else []

/-! ## Elements and arguments, given the listing of smaller sizes -/

section Pieces

variable (T : Scope → String → Nat → List Term)

/-- `cs:multiset`: elements in non-increasing order of size and of position in the listing of that
size, of total size `total`, the first at most `maxsize` and, at that size, at most at position
`maxpos` when there is one. The fuel bounds the recursion; the total falls by at least one at each
element. -/
def multiset (scope : Scope) (element : String) (policy : Policy) :
    Nat → Nat → Nat → Option Nat → List (List Term)
  | _, 0, _, _ => [[]]
  | 0, _ + 1, _, _ => []
  | fuel + 1, total + 1, maxsize, maxpos =>
      (upto (min (total + 1) maxsize)).flatMap fun n =>
        (pick (if n = maxsize then maxpos else none) 0 (T scope element n)).flatMap fun picked =>
          if allowed policy picked.1 then
            (multiset scope element policy fuel (total + 1 - n) n (some picked.2)).map
              (picked.1 :: ·)
          else []

/-- `cs:sequence`: elements in every order, of total size `total`. -/
def sequence (scope : Scope) (element : String) (policy : Policy) : Nat → Nat → List (List Term)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, total + 1 =>
      (upto (total + 1)).flatMap fun n =>
        (T scope element n).flatMap fun t =>
          if allowed policy t then
            (sequence scope element policy fuel (total + 1 - n)).map (t :: ·)
          else []

/-- `cs:elements`: a bag lists multisets, a vector every order. The runtime lists collections of
these two kinds only. -/
def elements (scope : Scope) (kind : CollType) (element : String) (policy : Policy)
    (total : Nat) : List (List Term) :=
  match kind with
  | .hashBag => multiset T scope element policy total total total none
  | .vec => sequence T scope element policy total total
  | .hashSet => []

/-- `cs:arg`: an argument of a size for one parameter. A collection argument counts one for its
node; a binder argument counts its body. Size zero lists nothing. -/
def arg (scope : Scope) : TermParam → Nat → List Term
  | .simple _ (.base sort), n => T scope sort n
  | .simple _ (.collection kind (.base element)), n + 1 =>
      (elements T scope kind element lawless n).map (.coll kind element)
  | .abstractionNamed _ _ type, n =>
      match binderSlot type with
      | some slot =>
          (T (teleScope scope.length slot.1 scope) slot.2 n).map (teleWrap scope.length slot.1)
      | none => []
  | _, _ => []

/-- `cs:args`: arguments of the given sizes for a parameter list. -/
def args (scope : Scope) : List TermParam → List Nat → List (List Term)
  | [], _ => [[]]
  | param :: params, n :: sizes =>
      (arg T scope param n).flatMap fun a => (args scope params sizes).map (a :: ·)
  | _ :: _, [] => []

/-- `cs:args-hole`: arguments of the given sizes with `hole` at position `j`. -/
def argsHole (scope : Scope) : List TermParam → Nat → List Nat → Term → List (List Term)
  | [], _, _, _ => [[]]
  | _ :: params, 0, sizes, inside => (args T scope params sizes).map (inside :: ·)
  | param :: params, j + 1, n :: sizes, inside =>
      (arg T scope param n).flatMap fun a => (argsHole scope params j sizes inside).map (a :: ·)
  | _ :: _, _ + 1, [], _ => []

end Pieces

/-! ## Terms by size -/

section Terms

variable (rules : List GrammarRule)

/-- `cs:terms-in` at size one: the bound names of the sort, its constants, and its empty
collections when the declared laws allow them. -/
def atoms (scope : Scope) (sort : String) : List Term :=
  boundOf scope sort ++ rules.flatMap fun rule =>
    if rule.category = sort then
      if rule.params = [] then [.node rule.label []]
      else
        match collectionOf rule.params with
        | some _ =>
            if countOk (policyOf rules rule) [] then [.node rule.label []] else []
        | none => []
    else []

/-- `cs:terms-in` at a size above one, given the listing of smaller sizes: each constructor of the
sort over arguments, or each collection constructor over elements its laws allow. -/
def compound (T : Scope → String → Nat → List Term) (scope : Scope) (sort : String)
    (size : Nat) : List Term :=
  rules.flatMap fun rule =>
    if rule.category = sort ∧ rule.params ≠ [] then
      match collectionOf rule.params with
      | some slot =>
          (elements T scope slot.1 slot.2 (policyOf rules rule) (size - 1)).filterMap
            fun es =>
              if countOk (policyOf rules rule) es then some (.node rule.label es)
              else none
      | none =>
          (parts (size - 1) rule.params.length).flatMap fun sizes =>
            (args T scope rule.params sizes).map (.node rule.label)
    else []

/-- One size of `cs:terms-in`, given the listing of smaller sizes. Size zero lists nothing. -/
def step (T : Scope → String → Nat → List Term) (scope : Scope) (sort : String) : Nat → List Term
  | 0 => []
  | 1 => atoms rules scope sort
  | size + 2 => compound rules T scope sort (size + 2)

/-- `cs:terms-in`, unfolded `fuel` times. -/
def listing : Nat → Scope → String → Nat → List Term
  | 0, _, _, _ => []
  | fuel + 1, scope, sort, size => step rules (listing fuel) scope sort size

/-- **`cs:terms-in rules scope sort size`**: the terms of a sort and a size in a scope. -/
def terms (scope : Scope) (sort : String) (size : Nat) : List Term :=
  listing rules size scope sort size

end Terms

/-! ## Contexts by size -/

/-- `cs:insert-anywhere`: the hole at every position of a list. -/
def insertAnywhere : List Term → List (List Term)
  | [] => [[.hole]]
  | t :: ts => (.hole :: t :: ts) :: (insertAnywhere ts).map (t :: ·)

/-- `cs:insert-hole`: the hole first in a bag, at every position in a vector. -/
def insertHole (kind : CollType) (rest : List Term) : List (List Term) :=
  match kind with
  | .hashBag => [.hole :: rest]
  | .vec => insertAnywhere rest
  | .hashSet => []

mutual

/-- `cs:plug pattern program`: every hole of the pattern replaced. -/
def plug : Term → Term → Term
  | .hole, q => q
  | .var level, _ => .var level
  | .node label args, q => .node label (plugList args q)
  | .bind level body, q => .bind level (plug body q)
  | .coll kind element es, q => .coll kind element (plugList es q)

/-- `cs:plug` on each term of a list. -/
def plugList : List Term → Term → List Term
  | [], _ => []
  | t :: ts, q => plug t q :: plugList ts q

end

section Contexts

variable (rules : List GrammarRule)

/-- `cs:slot-frame rules scope label params j f`: frames of size `f` with the hole in slot `j`, as
(sort of the slot, scope inside the frame, frame). -/
def slotFrames (scope : Scope) (label : String) (params : List TermParam) (j f : Nat) :
    List (String × Scope × Term) :=
  match params[j]? with
  | some (.simple _ (.base sort)) =>
      (parts (f - 1) (params.length - 1)).flatMap fun sizes =>
        (argsHole (terms rules) scope params j sizes .hole).map fun as =>
          (sort, scope, .node label as)
  | some (.simple _ (.collection kind (.base element))) =>
      (upto (f - 1)).flatMap fun c =>
        (parts (f - 1 - c) (params.length - 1)).flatMap fun sizes =>
          (elements (terms rules) scope kind element lawless (c - 1)).flatMap fun rest =>
            (insertHole kind rest).flatMap fun es =>
              (argsHole (terms rules) scope params j sizes (.coll kind element es)).map fun as =>
                (element, scope, .node label as)
  | some (.abstractionNamed _ _ type) =>
      match binderSlot type with
      | some slot =>
          (parts (f - 1) (params.length - 1)).flatMap fun sizes =>
            (argsHole (terms rules) scope params j sizes
                (teleWrap scope.length slot.1 .hole)).map fun as =>
              (slot.2, teleScope scope.length slot.1 scope, .node label as)
      | none => []
  | _ => []

/-- `cs:frame rules scope result f`: the frames of size `f` of a result sort. A collection
constructor holds the hole among elements its laws allow; another constructor holds it in one of
its slots. -/
def frames (scope : Scope) (result : String) (f : Nat) : List (String × Scope × Term) :=
  rules.flatMap fun rule =>
    if rule.category = result ∧ rule.params ≠ [] then
      match collectionOf rule.params with
      | some slot =>
          (elements (terms rules) scope slot.1 slot.2 (policyOf rules rule)
              (f - 1)).flatMap fun rest =>
            if remainderOk (policyOf rules rule) rest then
              (insertHole slot.1 rest).map fun es => (slot.2, scope, .node rule.label es)
            else []
      | none =>
          (List.range rule.params.length).flatMap fun j =>
            slotFrames rules scope rule.label rule.params j f
    else []

/-- `cs:context-in`, unfolded `fuel` times. -/
def contextsUpTo : Nat → Scope → String → String → Nat → List Term
  | 0, _, _, _, _ => []
  | _ + 1, _, holeSort, result, 0 => if holeSort = result then [.hole] else []
  | fuel + 1, scope, holeSort, result, size + 1 =>
      (upto (size + 1)).flatMap fun f =>
        (frames rules scope result f).flatMap fun frame =>
          (contextsUpTo fuel frame.2.1 holeSort frame.1 (size + 1 - f)).map (plug frame.2.2)

/-- **`cs:context-in rules scope hole result size`**: the contexts of a size with a hole of sort
`holeSort` and a result of sort `result`. -/
def contextIn (scope : Scope) (holeSort result : String) (size : Nat) : List Term :=
  contextsUpTo rules (size + 1) scope holeSort result size

/-- `cs:sorts`: the sorts of the constructors. -/
def sorts : List String := (rules.map GrammarRule.category).eraseDups

/-- **`cs:contexts stage hole size`**: the contexts of a size at every result sort. -/
def contexts (holeSort : String) (size : Nat) : List (String × Term) :=
  (sorts rules).flatMap fun result => (contextIn rules [] holeSort result size).map (result, ·)

end Contexts

/-! ## Facts about the helpers -/

theorem flatMap_congr' {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
        ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem mem_upto {n k : Nat} : n ∈ upto k ↔ 1 ≤ n ∧ n ≤ k := by
  induction k with
  | zero => simp only [upto, List.not_mem_nil, false_iff]; omega
  | succ k ih => simp only [upto, List.mem_cons, ih]; omega

theorem length_le_sum : ∀ {l : List Nat}, (∀ n ∈ l, 1 ≤ n) → l.length ≤ l.sum
  | [], _ => Nat.le_refl 0
  | n :: l, h => by
      have rest := length_le_sum (l := l) fun m hm => h m (List.mem_cons_of_mem n hm)
      have first := h n List.mem_cons_self
      simp only [List.length_cons, List.sum_cons]
      omega

theorem le_sum_of_mem : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.sum
  | m :: l, n, member => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp member with rfl | inner
      · omega
      · have := le_sum_of_mem inner
        omega

theorem mem_parts : ∀ {k total : Nat} {sizes : List Nat},
    sizes ∈ parts total k ↔ sizes.length = k ∧ (∀ n ∈ sizes, 1 ≤ n) ∧ sizes.sum = total
  | 0, total, sizes => by
      cases sizes with
      | nil => by_cases h : total = 0 <;> simp [parts, h]; omega
      | cons n rest => by_cases h : total = 0 <;> simp [parts, h]
  | k + 1, total, sizes => by
      simp only [parts, List.mem_flatMap, List.mem_map, mem_upto]
      constructor
      · rintro ⟨n, ⟨one, le⟩, rest, member, rfl⟩
        obtain ⟨length, positive, sum⟩ := (mem_parts (k := k)).mp member
        refine ⟨by simp [length], ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact one
          · exact positive m hm
        · simp only [List.sum_cons, sum]
          omega
      · rintro ⟨length, positive, sum⟩
        cases sizes with
        | nil => simp at length
        | cons n rest =>
            have restLength : rest.length = k := by simpa using length
            have restPositive : ∀ m ∈ rest, 1 ≤ m :=
              fun m hm => positive m (List.mem_cons_of_mem n hm)
            have bound := length_le_sum restPositive
            have one := positive n List.mem_cons_self
            simp only [List.sum_cons] at sum
            exact ⟨n, ⟨one, by omega⟩, rest,
              (mem_parts (k := k)).mpr ⟨restLength, restPositive, by omega⟩, rfl⟩

theorem le_of_mem_parts {k total : Nat} {sizes : List Nat} (member : sizes ∈ parts total k) :
    ∀ n ∈ sizes, n ≤ total := by
  intro n hn
  have := le_sum_of_mem hn
  rw [(mem_parts.mp member).2.2] at this
  exact this

theorem mem_boundOf {scope : Scope} {sort : String} {t : Term} :
    t ∈ boundOf scope sort ↔ ∃ level, t = .var level ∧ (level, sort) ∈ scope := by
  unfold boundOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨level, s⟩, member, found⟩
    by_cases h : s = sort
    · subst h
      simp only [ite_true, Option.some.injEq] at found
      exact ⟨level, found.symm, member⟩
    · simp [h] at found
  · rintro ⟨level, rfl, member⟩
    exact ⟨(level, sort), member, by simp⟩

theorem mem_pick {limit : Option Nat} {t : Term} {i : Nat} :
    ∀ {start : Nat} {ts : List Term}, (t, i) ∈ pick limit start ts ↔
      start ≤ i ∧ ts[i - start]? = some t ∧ limit.all (i ≤ ·) = true
  | start, [] => by simp [pick]
  | start, u :: us => by
      unfold pick
      split
      · rename_i within
        rw [List.mem_cons, mem_pick]
        constructor
        · rintro (same | ⟨le, found, lim⟩)
          · simp only [Prod.mk.injEq] at same
            obtain ⟨rfl, rfl⟩ := same
            exact ⟨Nat.le_refl _, by simp, within⟩
          · refine ⟨by omega, ?_, lim⟩
            have shift : i - start = (i - (start + 1)) + 1 := by omega
            rw [shift, List.getElem?_cons_succ]
            exact found
        · rintro ⟨le, found, lim⟩
          rcases Nat.eq_or_lt_of_le le with rfl | lt
          · left
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
            rw [found]
          · right
            refine ⟨lt, ?_, lim⟩
            have shift : i - start = (i - (start + 1)) + 1 := by omega
            rw [shift, List.getElem?_cons_succ] at found
            exact found
      · rename_i beyond
        simp only [List.not_mem_nil, false_iff, not_and]
        intro le _ lim
        apply beyond
        cases limit with
        | none => rfl
        | some bound =>
            simp only [Option.all_some, decide_eq_true_eq] at lim ⊢
            omega

/-! ## Enough fuel

Each nested listing is at a smaller size, so the listing of a size depends on the smaller sizes
only, and any fuel at least the size gives the same answer. -/

section Fuel

variable {T₁ T₂ : Scope → String → Nat → List Term}

theorem multiset_congr {scope : Scope} {element : String} {policy : Policy} :
    ∀ (fuel total maxsize : Nat) (maxpos : Option Nat),
      (∀ k, k ≤ total → T₁ scope element k = T₂ scope element k) →
      multiset T₁ scope element policy fuel total maxsize maxpos =
        multiset T₂ scope element policy fuel total maxsize maxpos
  | _, 0, _, _, _ => by simp only [multiset]
  | 0, _ + 1, _, _, _ => by simp only [multiset]
  | fuel + 1, total + 1, maxsize, maxpos, same => by
      simp only [multiset]
      apply flatMap_congr'
      intro n member
      have bound : n ≤ total + 1 := by have := (mem_upto.mp member).2; omega
      rw [same n bound]
      apply flatMap_congr'
      intro picked _
      rw [multiset_congr fuel (total + 1 - n) n (some picked.2)
        (fun k le => same k (by omega))]

theorem sequence_congr {scope : Scope} {element : String} {policy : Policy} :
    ∀ (fuel total : Nat), (∀ k, k ≤ total → T₁ scope element k = T₂ scope element k) →
      sequence T₁ scope element policy fuel total = sequence T₂ scope element policy fuel total
  | _, 0, _ => by simp only [sequence]
  | 0, _ + 1, _ => by simp only [sequence]
  | fuel + 1, total + 1, same => by
      simp only [sequence]
      apply flatMap_congr'
      intro n member
      have bound : n ≤ total + 1 := (mem_upto.mp member).2
      rw [same n bound]
      apply flatMap_congr'
      intro t _
      rw [sequence_congr fuel (total + 1 - n) (fun k le => same k (by omega))]

theorem elements_congr {scope : Scope} {element : String} {policy : Policy} {total : Nat}
    (kind : CollType) (same : ∀ k, k ≤ total → T₁ scope element k = T₂ scope element k) :
    elements T₁ scope kind element policy total = elements T₂ scope kind element policy total := by
  cases kind with
  | hashBag => exact multiset_congr total total total none same
  | vec => exact sequence_congr total total same
  | hashSet => rfl

theorem arg_congr {scope : Scope} (param : TermParam) {n : Nat}
    (same : ∀ k, k ≤ n → ∀ s e, T₁ s e k = T₂ s e k) :
    arg T₁ scope param n = arg T₂ scope param n := by
  rcases param with ⟨name, type⟩ | ⟨binder, name, type⟩ | ⟨binders, name, type⟩
  · rcases type with sort | ⟨d, c⟩ | d | ⟨kind, element⟩
    · show T₁ scope sort n = T₂ scope sort n
      exact same n (Nat.le_refl n) scope sort
    · rfl
    · rfl
    · rcases element with element | ⟨d, c⟩ | d | ⟨k', e'⟩
      · rcases n with _ | n
        · rfl
        · show (elements T₁ scope kind element lawless n).map (Term.coll kind element) =
            (elements T₂ scope kind element lawless n).map (Term.coll kind element)
          rw [elements_congr kind (fun k le => same k (by omega) scope element)]
      · rfl
      · rfl
      · rfl
  · show (match binderSlot type with
        | some slot =>
            (T₁ (teleScope scope.length slot.1 scope) slot.2 n).map (teleWrap scope.length slot.1)
        | none => []) =
      (match binderSlot type with
        | some slot =>
            (T₂ (teleScope scope.length slot.1 scope) slot.2 n).map (teleWrap scope.length slot.1)
        | none => [])
    split
    · rw [same n (Nat.le_refl n)]
    · rfl
  · rfl

theorem args_congr {scope : Scope} :
    ∀ (params : List TermParam) (sizes : List Nat) (bound : Nat), (∀ n ∈ sizes, n ≤ bound) →
      (∀ k, k ≤ bound → ∀ s e, T₁ s e k = T₂ s e k) →
      args T₁ scope params sizes = args T₂ scope params sizes
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | param :: params, n :: sizes, bound, within, same => by
      simp only [args]
      rw [arg_congr param (fun k le => same k (le.trans (within n List.mem_cons_self))),
        args_congr params sizes bound (fun m hm => within m (List.mem_cons_of_mem n hm)) same]

theorem compound_congr (rules : List GrammarRule) {scope : Scope} {sort : String} {size : Nat}
    (same : ∀ k, k ≤ size → ∀ s e, T₁ s e k = T₂ s e k) :
    compound rules T₁ scope sort (size + 1) = compound rules T₂ scope sort (size + 1) := by
  unfold compound
  simp only [Nat.add_sub_cancel]
  apply flatMap_congr'
  intro rule _
  split
  · split
    · rename_i slot _
      rw [elements_congr slot.1 (fun k le => same k le scope slot.2)]
    · apply flatMap_congr'
      intro sizes member
      rw [args_congr rule.params sizes size (le_of_mem_parts member) same]
  · rfl

theorem step_congr (rules : List GrammarRule) {scope : Scope} {sort : String} :
    ∀ {size : Nat}, (∀ k, k < size → ∀ s e, T₁ s e k = T₂ s e k) →
      step rules T₁ scope sort size = step rules T₂ scope sort size
  | 0, _ => rfl
  | 1, _ => rfl
  | size + 2, same => compound_congr rules (size := size + 1) (fun k le => same k (by omega))

end Fuel

section Equations

variable (rules : List GrammarRule)

/-- Any fuel at least the size lists the same terms. -/
theorem listing_stable : ∀ (fuel size : Nat), size ≤ fuel → ∀ scope sort,
    listing rules fuel scope sort size = terms rules scope sort size := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro size le scope sort
    unfold terms
    cases fuel with
    | zero =>
        have : size = 0 := by omega
        subst this
        rfl
    | succ fuel =>
        cases size with
        | zero => rfl
        | succ size =>
            show step rules (listing rules fuel) scope sort (size + 1) =
              step rules (listing rules size) scope sort (size + 1)
            apply step_congr
            intro k lt s e
            rw [ih fuel (by omega) k (by omega) s e, ih size (by omega) k (by omega) s e]

theorem terms_zero (scope : Scope) (sort : String) : terms rules scope sort 0 = [] := rfl

theorem terms_one (scope : Scope) (sort : String) :
    terms rules scope sort 1 = atoms rules scope sort := rfl

/-- **The runtime's equation for sizes above one**: a constructor or a collection over the terms
of smaller sizes. -/
theorem terms_succ_succ (scope : Scope) (sort : String) (size : Nat) :
    terms rules scope sort (size + 2) = compound rules (terms rules) scope sort (size + 2) := by
  show step rules (listing rules (size + 1)) scope sort (size + 2) = _
  exact compound_congr rules (size := size + 1)
    (fun k le s e => listing_stable rules (size + 1) k le s e)

/-- Any fuel above the size lists the same contexts. -/
theorem contextsUpTo_stable : ∀ (fuel size : Nat), size < fuel → ∀ scope holeSort result,
    contextsUpTo rules fuel scope holeSort result size = contextIn rules scope holeSort result size := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro size lt scope holeSort result
    unfold contextIn
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases size with
    | zero => rfl
    | succ size =>
        simp only [contextsUpTo]
        apply flatMap_congr'
        intro f member
        apply flatMap_congr'
        intro frame _
        have one := (mem_upto.mp member).1
        rw [ih fuel (by omega) (size + 1 - f) (by omega),
          ih (size + 1) (by omega) (size + 1 - f) (by omega)]

theorem contextIn_zero (scope : Scope) (holeSort result : String) :
    contextIn rules scope holeSort result 0 = if holeSort = result then [.hole] else [] := rfl

/-- **The runtime's equation for contexts**: a frame of each size plugged with a context of the
remaining size. -/
theorem contextIn_succ (scope : Scope) (holeSort result : String) (size : Nat) :
    contextIn rules scope holeSort result (size + 1) =
      (upto (size + 1)).flatMap fun f =>
        (frames rules scope result f).flatMap fun frame =>
          (contextIn rules frame.2.1 holeSort frame.1 (size + 1 - f)).map (plug frame.2.2) := by
  show contextsUpTo rules (size + 1 + 1) scope holeSort result (size + 1) = _
  simp only [contextsUpTo]
  apply flatMap_congr'
  intro f member
  apply flatMap_congr'
  intro frame _
  have one := (mem_upto.mp member).1
  rw [contextsUpTo_stable rules (size + 1) (size + 1 - f) (by omega)]

end Equations

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Listing
