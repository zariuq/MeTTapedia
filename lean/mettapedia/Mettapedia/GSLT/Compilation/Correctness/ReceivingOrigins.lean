module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingWords
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.OSLF.MeTTaIL.PatternLexOrder
public import Mettapedia.OSLF.MeTTaIL.Substitution
public import Mathlib.Data.List.Sort

/-!
# Receiving proof addresses computed from the declarations

A module replaces a binary operation by a collection constructor (`P => Bag . xs:HashBag(T)`).
How the constructor receives the arguments of an application is fixed by the elaborated target
language, not by the source equations directly: the module elaboration declares an algebra for
the constructor (`ModuleSource.declareAlgebras`) only when it is bare, has a binary origin, the
equations state associativity and a single unit (on both sides for a vector), and no other
constructor has its collection kind. A constructor that keeps its label, by `![wrapped]` or
because another constructor shares its carrier, has none. `receptionOf` reads the constructor
and its algebra from the elaborated language (`Reception`); `table` pairs the replaced labels of
a module (`replacements`) with them.

* **Target normal forms** (`image`). An application of a replaced operation becomes a collection
  of its receiving constructor. When the constructor folds, a nested collection of the same
  constructor is spliced, its unit is removed and a singleton collapses to its member; these
  laws act per constructor, so a unit shared with another constructor, or a collection of
  another constructor, is never spliced. A constructor without an algebra keeps both arguments
  as members. Binder display names are erased; collections are presented canonically.
* **Contributions** (`contributions`). Each argument contributes the members of its image to the
  receiving collection, each with its subject address: an argument that is itself an
  application received by the same folding constructor is traced argument by argument.
* **Keys** (`ckey`). Members are compared by a structural key on target normal forms: bound
  variables of the binders around the collection first, outermost first; then a member's own
  bound variables; then names by their characters, a prefix first; applications by their head
  and then their arguments; bags and sets by their sorted members. Binder display names play no
  part (`ckey_erase`), and weakening an open member under one more binder keeps its key
  (`ckey_lift`).
* **Words** (`word`). The occurrences sorted by their keys, keeping source order among equal
  keys, give the bag placement (`bagOrder`); a set places equal members at one position
  (`setRank`); a vector keeps source order. The receiving word is the address emitted from the
  contributions of the fields (`Packing.address`); a variable is a group field when the
  constructor folds and a member field otherwise. Given the placement, it is the only word that
  reads the carried partition (`carries_iff_word`). The placement is the content: the identity
  placement also has a unique word, which reads a different partition.

Replay of a binary bag step (`Replays`) accepts exactly the choices of pool positions that carry
the arguments' members (`replays_iff`): with equal members there are several, none singled out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (ser lexLe lexLe_refl lexLe_total lexLe_trans)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing
open Mettapedia.GSLT.Compilation.Correctness.ReceivingWords (CarriesWord binary)

/-! ## Receptions, read from the elaborated declarations -/

/-- How a collection constructor of an elaborated language receives the arguments of the binary
operation it replaced: its label, its collection kind and the algebra the language declares. -/
structure Reception where
  label : String
  kind : CollType
  algebra : Option CollectionAlgebra
  deriving DecidableEq

namespace Reception

/-- The language declares the constructor flattening: a nested collection of the constructor is
spliced, a singleton collection is its member and a declared unit is absorbed. -/
def folds (r : Reception) : Bool := r.algebra.any (·.flatten)

/-- The declared unit. -/
def unit (r : Reception) : Option String := r.algebra.bind (·.unit)

/-- The field of a pattern variable of a receiving collection: a group of members, possibly
none, when the constructor folds; exactly one member otherwise. -/
def field (r : Reception) : Field := if r.folds then .group else .member

end Reception

/-- **The reception of a constructor of an elaborated language**: a constructor whose only
parameter is a collection, with the algebra the language declares for it. -/
def receptionOf (language : LanguageDef) (label : String) : Option Reception :=
  (language.terms.find? (·.label == label)).bind fun rule =>
    match rule.params with
    | [.simple _ (.collection kind _)] => some ⟨label, kind, rule.algebra?⟩
    | _ => none

/-- The replacements of a block: each replaced label with the label of its constructor. -/
def blockReplacements : Mettapedia.GSLT.LanguageDef.ModuleSource.Block → List (String × String)
  | .replacements written => written.map fun r => (r.old, r.rule.label)
  | _ => []

/-- **The replacement layers a theory expression applies**, in the order of elaboration: those of
an application's arguments, then those of the applied theory's body; those of an extension's
base, then its own replacements. A theory that is written but not applied contributes none.
`fuel` bounds the nesting of applications. -/
def layersOf (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module) :
    ℕ → Mettapedia.GSLT.LanguageDef.ModuleSource.Expr → List (List (String × String))
  | 0, _ => []
  | n + 1, .apply path args =>
    args.flatMap (layersOf m n) ++
      match m.theories.find? (fun t => [t.name] == path) with
      | some t => layersOf m n t.body
      | none => []
  | n + 1, .extend base blocks =>
    (match base with
      | some b => layersOf m n b
      | none => []) ++
      (match blocks.flatMap blockReplacements with
        | [] => []
        | written => [written])
  | n + 1, .join l r => layersOf m n l ++ layersOf m n r
  | n + 1, .letIn _ v b => layersOf m n v ++ layersOf m n b
  | _ + 1, .ref _ => []

/-- The route of a theory of a module: the replacement layers its application applies. -/
def routeOf (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module) (theory : String) :
    List (List (String × String)) :=
  layersOf m (4 * (m.theories.length + 1)) (.apply [theory] [])

/-- The receptions of the replaced operations, by source label. -/
abbrev Table := String → Option Reception

/-- The receptions of a route's replacements in the elaborated target language: a replaced
label whose new constructor is a collection constructor of the target. -/
def table (replaced : List (String × String)) (target : LanguageDef) : Table :=
  fun h => (replaced.lookup h).bind (receptionOf target)

/-- The renamings of a route's replacements: a replaced label whose new constructor is not a
collection constructor of the target, such as a constant `A => Last`. -/
def renameOf (replaced : List (String × String)) (target : LanguageDef) : String → String :=
  fun h => match replaced.lookup h with
    | some l => if (receptionOf target l).isSome then h else l
    | none => h

/-! ## Sorting -/

/-- Insert before the first element that is not smaller. -/
def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy le a bs

/-- Stable insertion sort: equal elements keep their order. -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insertBy le a (sortBy le as)

/-- Remove adjacent repetitions. -/
def squeeze {α : Type} [DecidableEq α] : List α → List α
  | a :: b :: bs => if a = b then squeeze (b :: bs) else a :: squeeze (b :: bs)
  | as => as

theorem sortBy_eq {α : Type} (r : α → α → Prop) [DecidableRel r] (l : List α) :
    sortBy (fun a b => decide (r a b)) l = l.insertionSort r := by
  induction l with
  | nil => rw [List.insertionSort_nil]; rfl
  | cons a l ih =>
    rw [sortBy, ih, List.insertionSort_cons]
    generalize l.insertionSort r = m
    induction m with
    | nil => rw [List.orderedInsert_nil]; rfl
    | cons b m ih' =>
      rw [insertBy, List.orderedInsert_cons]
      by_cases h : r a b
      · simp [h]
      · simp [h, ih']

theorem sortBy_perm {α : Type} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  have h := sortBy_eq (fun a b => le a b = true) l
  simp only [Bool.decide_eq_true] at h
  rw [h]
  exact List.perm_insertionSort _ _

/-! ## Target normal forms -/

/-- The canonical presentation order of members: their structural serialization. -/
def presentLe (a b : Pattern) : Bool := lexLe (ser a) (ser b)

/-- The canonical presentation of a collection's members: sorted for a bag, sorted without
repetitions for a set, in order for a vector. -/
def arrange : CollType → List Pattern → List Pattern
  | .vec, es => es
  | .hashBag, es => sortBy presentLe es
  | .hashSet, es => squeeze (sortBy presentLe es)

/-- The unit of a reception, as a term. -/
def unitTerm (r : Reception) : Option Pattern := r.unit.map fun u => .apply u []

/-- The members a target term contributes to a collection of `r`: none for the unit, its members
for a collection of `r`, itself otherwise; when `r` does not fold, always itself. -/
def splice (r : Reception) (v : Pattern) : List Pattern :=
  if r.folds then
    if unitTerm r = some v then []
    else match v with
      | .apply h [.collection k es none] => if h = r.label ∧ k = r.kind then es else [v]
      | _ => [v]
  else [v]

/-- The normal form of a folding collection of `r` with presented members: no member is the
empty collection, which is the unit if one is declared, and one member is that member. -/
def collapse (r : Reception) : List Pattern → Pattern
  | [] => (unitTerm r).getD (.apply r.label [.collection r.kind [] none])
  | [e] => e
  | es => .apply r.label [.collection r.kind es none]

/-- The collection of `r` with the given members, in normal form. -/
def assemble (r : Reception) (members : List Pattern) : Pattern :=
  if r.folds then collapse r (arrange r.kind members)
  else .apply r.label [.collection r.kind (arrange r.kind members) none]

mutual

/-- **The target normal form of a source term.** Each application of a replaced operation
becomes a collection of its receiving constructor, by the laws of that constructor alone;
binder display names are erased. -/
def image (T : Table) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply h xs =>
    match T h, imageList T xs with
    | some r, [v₁, v₂] => assemble r (splice r v₁ ++ splice r v₂)
    | _, vs => .apply h vs
  | .lambda _ b => .lambda none (image T b)
  | .multiLambda n _ b => .multiLambda n [] (image T b)
  | .subst b x => .subst (image T b) (image T x)
  | .collection k es rest => .collection k (arrange k (imageList T es)) rest
termination_by structural t => t

def imageList (T : Table) : List Pattern → List Pattern
  | [] => []
  | x :: xs => image T x :: imageList T xs
termination_by structural xs => xs

end

theorem imageList_eq_map (T : Table) : ∀ xs : List Pattern, imageList T xs = xs.map (image T)
  | [] => rfl
  | x :: xs => by rw [imageList, imageList_eq_map T xs, List.map_cons]

mutual

/-- **A later stage that renames constructors**, as `A => Last`: every application's head is
renamed, inside members too, and collections are presented again. -/
def relabel (ρ : String → String) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply h xs => .apply (ρ h) (relabelList ρ xs)
  | .lambda n b => .lambda n (relabel ρ b)
  | .multiLambda n ns b => .multiLambda n ns (relabel ρ b)
  | .subst b x => .subst (relabel ρ b) (relabel ρ x)
  | .collection k es rest => .collection k (arrange k (relabelList ρ es)) rest
termination_by structural t => t

def relabelList (ρ : String → String) : List Pattern → List Pattern
  | [] => []
  | x :: xs => relabel ρ x :: relabelList ρ xs
termination_by structural xs => xs

end

/-! ## Contributions -/

mutual

/-- **The contributions of an argument** to a receiving collection of `r`, each with its subject
address. An application of an operation received by the same folding constructor is traced
argument by argument; any other argument contributes the members of its image. -/
def contributions (T : Table) (r : Reception) (here : List ℕ) :
    Pattern → List (List ℕ × Pattern)
  | .apply h xs =>
    if T h = some r ∧ r.folds = true ∧ xs.length = 2 then spread T r here 0 xs
    else (splice r (image T (.apply h xs))).map (here, ·)
  | .bvar i => (splice r (image T (.bvar i))).map (here, ·)
  | .fvar x => (splice r (image T (.fvar x))).map (here, ·)
  | .lambda n b => (splice r (image T (.lambda n b))).map (here, ·)
  | .multiLambda n ns b => (splice r (image T (.multiLambda n ns b))).map (here, ·)
  | .subst b x => (splice r (image T (.subst b x))).map (here, ·)
  | .collection k es rest => (splice r (image T (.collection k es rest))).map (here, ·)
termination_by structural t => t

/-- The contributions of the arguments `xs`, numbered from `i`, below `here`. -/
def spread (T : Table) (r : Reception) (here : List ℕ) :
    ℕ → List Pattern → List (List ℕ × Pattern)
  | _, [] => []
  | i, x :: xs => contributions T r (here ++ [i]) x ++ spread T r here (i + 1) xs
termination_by structural _ xs => xs

end

/-- The number of contributions of each argument. -/
def spreadSizes (T : Table) (r : Reception) (here : List ℕ) : ℕ → List Pattern → List ℕ
  | _, [] => []
  | i, x :: xs => (contributions T r (here ++ [i]) x).length :: spreadSizes T r here (i + 1) xs

theorem spread_length (T : Table) (r : Reception) (here : List ℕ) :
    ∀ (i : ℕ) (xs : List Pattern), (spread T r here i xs).length = (spreadSizes T r here i xs).sum
  | _, [] => rfl
  | i, x :: xs => by
    rw [spread, spreadSizes, List.length_append, spread_length T r here (i + 1) xs, List.sum_cons]

theorem spreadSizes_length (T : Table) (r : Reception) (here : List ℕ) :
    ∀ (i : ℕ) (xs : List Pattern), (spreadSizes T r here i xs).length = xs.length
  | _, [] => rfl
  | i, x :: xs => by
    rw [spreadSizes, List.length_cons, spreadSizes_length T r here (i + 1) xs, List.length_cons]

/-! ## Keys -/

/-- A name: its character codes past the terminator, then the terminator. -/
def nameKey (s : String) : List ℕ := s.toList.map (fun c => c.toNat + 1) ++ [0]

def kindKey : CollType → ℕ
  | .vec => 0
  | .hashBag => 1
  | .hashSet => 2

mutual

/-- **The structural key of a member** below `d` binders around its collection and `k` binders
of its own. A bound variable of the binders around the collection comes first, by its binder's
level, outermost first; an index beyond those `d` binders next, by how far beyond; a bound
variable of the member's own binders after that. Binder display names are ignored, the members of
a bag or a set are compared as a sorted list, and a collection's rest is part of its key. -/
def ckey (d : ℕ) : ℕ → Pattern → List ℕ
  | k, .bvar i =>
    if i < k then [2, i] else if i - k < d then [1, 0, d - 1 - (i - k)] else [1, 1, i - k - d]
  | _, .fvar x => 3 :: nameKey x
  | k, .apply h xs => 4 :: nameKey h ++ (ckeyEach d k xs).flatten ++ [0]
  | k, .lambda _ b => 5 :: ckey d (k + 1) b
  | k, .multiLambda n _ b => 6 :: n :: ckey d (k + n) b
  | k, .subst b x => 7 :: ckey d (k + 1) b ++ ckey d k x
  | k, .collection c es rest =>
    8 :: kindKey c ::
      (match c with
        | .vec => ckeyEach d k es
        | _ => sortBy lexLe (ckeyEach d k es)).flatten ++ 0 ::
      (match rest with
        | none => [0]
        | some r => 1 :: nameKey r)
termination_by structural _ t => t

def ckeyEach (d : ℕ) (k : ℕ) : List Pattern → List (List ℕ)
  | [] => []
  | x :: xs => ckey d k x :: ckeyEach d k xs
termination_by structural xs => xs

end

theorem ckeyEach_eq_map (d k : ℕ) : ∀ xs : List Pattern, ckeyEach d k xs = xs.map (ckey d k)
  | [] => rfl
  | x :: xs => by rw [ckeyEach, ckeyEach_eq_map d k xs, List.map_cons]

/-! ## Receiving order, placement and word -/

/-- The occurrences sorted by their keys, keeping source order among equal keys. -/
def bagOrder (key : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  sortBy (fun i j => lexLe (key i) (key j)) (List.range n)

/-- The distinct keys, in order. -/
def distinctKeys (key : ℕ → List ℕ) (n : ℕ) : List (List ℕ) :=
  squeeze (sortBy lexLe ((List.range n).map key))

/-- The receiving position of an occurrence in a set: the rank of its key. -/
def setRank (key : ℕ → List ℕ) (n : ℕ) (k : ℕ) : ℕ := (distinctKeys key n).idxOf (key k)

def setOrder (key : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  sortBy (fun i j => decide (setRank key n i ≤ setRank key n j)) (List.range n)

/-- Where each occurrence lands. -/
def placement : CollType → (ℕ → List ℕ) → ℕ → Placement
  | .hashBag, key, n => bagPlacement (bagOrder key n)
  | .hashSet, key, n => ⟨setRank key n, ∅⟩
  | .vec, _, _ => Placement.identity

/-- The occurrences in receiving order. -/
def order : CollType → (ℕ → List ℕ) → ℕ → List ℕ
  | .hashBag, key, n => bagOrder key n
  | .hashSet, key, n => setOrder key n
  | .vec, _, n => List.range n

/-- The field an occurrence belongs to, for fields contributing `sizes` occurrences in turn. -/
def fieldOf (sizes : List ℕ) (k : ℕ) : ℕ :=
  (List.range sizes.length).countP fun i => decide ((sizes.take (i + 1)).sum ≤ k)

/-- **The receiving word** of a collection whose fields contribute `sizes` occurrences, in
order, keyed by `key`. -/
def word (kind : CollType) (key : ℕ → List ℕ) (sizes : List ℕ) (fields : List Field) : Word :=
  address kind (placement kind key sizes.sum) (Finset.range sizes.sum) (fieldOf sizes)
    (List.range sizes.length) (order kind key sizes.sum) fields

theorem fieldOf_monotone (sizes : List ℕ) : Monotone (fieldOf sizes) := by
  intro j k h
  unfold fieldOf
  refine List.countP_mono_left fun i _ hi => ?_
  simp only [decide_eq_true_eq] at hi ⊢
  omega

theorem fieldOf_lt (sizes : List ℕ) {k : ℕ} (hk : k < sizes.sum) : fieldOf sizes k < sizes.length := by
  have nonempty : sizes.length ≠ 0 := by
    intro h
    rw [List.length_eq_zero_iff.mp h, List.sum_nil] at hk
    exact Nat.not_lt_zero _ hk
  have split := List.length_eq_countP_add_countP
    (fun i => decide ((sizes.take (i + 1)).sum ≤ k)) (l := List.range sizes.length)
  rw [List.length_range] at split
  have last : 0 < (List.range sizes.length).countP
      (fun i => decide ¬(decide ((sizes.take (i + 1)).sum ≤ k)) = true) := by
    rw [List.countP_pos_iff]
    refine ⟨sizes.length - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero nonempty), List.take_length]
    simpa using hk
  unfold fieldOf
  omega

/-- Two fields of sizes `l` and `r`: the first `l` occurrences belong to the first. -/
theorem fieldOf_pair (l r k : ℕ) (hk : k < l + r) : fieldOf [l, r] k = if k < l then 0 else 1 := by
  unfold fieldOf
  rw [show [l, r].length = 2 from rfl, show List.range 2 = [0, 1] from rfl]
  by_cases h : k < l
  · simp [h, Nat.not_le.mpr h, Nat.not_le.mpr hk]
  · simp [h, Nat.le_of_not_lt h, Nat.not_le.mpr hk]

theorem over_range (sizes : List ℕ) :
    Contributions.over (Finset.range sizes.sum) (fieldOf sizes) (List.range sizes.length).toFinset =
      Finset.range sizes.sum := by
  ext k
  simp only [Contributions.over, Finset.mem_filter, List.mem_toFinset, List.mem_range,
    Finset.mem_range]
  exact ⟨And.left, fun h => ⟨h, fieldOf_lt sizes h⟩⟩

theorem bagOrder_perm (key : ℕ → List ℕ) (n : ℕ) : (bagOrder key n).Perm (List.range n) :=
  sortBy_perm _ _

theorem setOrder_perm (key : ℕ → List ℕ) (n : ℕ) : (setOrder key n).Perm (List.range n) :=
  sortBy_perm _ _

theorem bagOrder_finset (key : ℕ → List ℕ) (n : ℕ) :
    (bagOrder key n).toFinset = Finset.range n := by
  ext k
  rw [List.mem_toFinset, (bagOrder_perm key n).mem_iff, List.mem_range, Finset.mem_range]

theorem order_live (kind : CollType) (key : ℕ → List ℕ) (n : ℕ) :
    (order kind key n).toFinset = Finset.range n := by
  have perm : (order kind key n).Perm (List.range n) := by
    cases kind with
    | hashBag => exact bagOrder_perm key n
    | hashSet => exact setOrder_perm key n
    | vec => exact List.Perm.refl _
  ext k
  rw [List.mem_toFinset, perm.mem_iff, List.mem_range, Finset.mem_range]

theorem setOrder_sorted (key : ℕ → List ℕ) (n : ℕ) :
    ((setOrder key n).map (setRank key n)).Pairwise (· ≤ ·) := by
  let r : ℕ → ℕ → Prop := fun i j => setRank key n i ≤ setRank key n j
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h k => le_trans h k⟩
  unfold setOrder
  rw [sortBy_eq r]
  exact List.pairwise_map.mpr (List.pairwise_insertionSort r (List.range n))

/-- **The receiving word.** Given the placement, a word reads the carried partition exactly when
every member field receives one position and the word is `word`. -/
theorem carries_iff_word (kind : CollType) (key : ℕ → List ℕ) (sizes : List ℕ)
    (fields : List Field) (ds : Word) :
    CarriesWord kind fields (placement kind key sizes.sum) (Finset.range sizes.sum)
        (fieldOf sizes) (List.range sizes.length) ds ↔
      List.Forall₂ (fun f (group : Pool) => f = .member → group.card = 1) fields
          (partition (placement kind key sizes.sum) (Finset.range sizes.sum) (fieldOf sizes)
            (List.range sizes.length)) ∧
        ds = word kind key sizes fields := by
  have ord : Contributions.Ordered (Finset.range sizes.sum) (fieldOf sizes) kind :=
    fun _ => (fieldOf_monotone sizes).monotoneOn _
  have live := over_range sizes
  have ranks : kind ≠ .vec → Order (placement kind key sizes.sum)
      (Contributions.over (Finset.range sizes.sum) (fieldOf sizes)
        (List.range sizes.length).toFinset) (order kind key sizes.sum) := by
    intro notVec
    rw [live]
    cases kind with
    | hashBag =>
      have := (bag_order (closed := true) (bagOrder key sizes.sum)
        ((bagOrder_perm key sizes.sum).nodup_iff.mpr List.nodup_range)).1
      rw [bagOrder_finset] at this
      exact this
    | hashSet => exact ⟨order_live .hashSet key sizes.sum, setOrder_sorted key sizes.sum⟩
    | vec => exact absurd rfl notVec
  have fit : (placement kind key sizes.sum).Fits kind true
      (Contributions.over (Finset.range sizes.sum) (fieldOf sizes)
        (List.range sizes.length).toFinset) := by
    rw [live]
    cases kind with
    | hashBag =>
      have := (bag_order (closed := true) (bagOrder key sizes.sum)
        ((bagOrder_perm key sizes.sum).nodup_iff.mpr List.nodup_range)).2
      rw [bagOrder_finset] at this
      exact this
    | hashSet =>
      exact ⟨fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | vec => exact Placement.identity_fits .vec true _
  unfold CarriesWord
  exact receives_iff List.pairwise_lt_range ord ranks fit

/-! ## Receiving occurrences -/

/-- The member read past the end of a list of members: a closed term, so that its key does not
depend on the binders around the collection. -/
def absent : Pattern := .fvar ""

/-- **A receiving occurrence**: a collection of `reception` in the target, below `depth` binders,
whose template fields are bound to the source terms `args`, in template order, with field kinds
`fields`. -/
structure Occurrence where
  reception : Reception
  depth : ℕ
  args : List Pattern
  fields : List Field

namespace Occurrence

variable (T : Table) (o : Occurrence)

/-- The contributions of all fields, in source order; each address starts with its field. -/
def all : List (List ℕ × Pattern) := spread T o.reception [] 0 o.args

/-- The number of contributions of each field. -/
def sizes : List ℕ := spreadSizes T o.reception [] 0 o.args

/-- The receiving members, in source order. -/
def members : List Pattern := (o.all T).map Prod.snd

/-- The key of each occurrence. -/
def key (k : ℕ) : List ℕ := ckey o.depth 0 ((o.members T).getD k absent)

/-- **The receiving word of the occurrence.** -/
def word : Word := ReceivingOrigins.word o.reception.kind (o.key T) (o.sizes T) o.fields

/-- The occurrences that land at a receiving position. -/
def sources (position : ℕ) : List ℕ :=
  (List.range (o.sizes T).sum).filter fun k =>
    (placement o.reception.kind (o.key T) (o.sizes T).sum).position k == position

theorem all_length : (o.all T).length = (o.sizes T).sum := spread_length T o.reception [] 0 o.args

end Occurrence

/-- An occurrence whose fields are pattern variables. -/
def ofVariables (r : Reception) (depth : ℕ) (args : List Pattern) : Occurrence :=
  ⟨r, depth, args, args.map fun _ => r.field⟩

/-! ## Binder display names play no part -/

theorem image_erase (T : Table) (t : Pattern) : image T t.eraseBinderMetadata = image T t := by
  induction t using Pattern.inductionOn with
  | hbvar => rfl
  | hfvar => rfl
  | happly h xs ih =>
    have same : imageList T (xs.map Pattern.eraseBinderMetadata) = imageList T xs := by
      rw [imageList_eq_map, imageList_eq_map, List.map_map]
      exact List.map_congr_left fun q hq => ih q hq
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, image, same]
  | hlambda n b ih => simp only [Pattern.eraseBinderMetadata, image, ih]
  | hmultiLambda n ns b ih => simp only [Pattern.eraseBinderMetadata, image, ih]
  | hsubst b x ihb ihx => simp only [Pattern.eraseBinderMetadata, image, ihb, ihx]
  | hcollection k es rest ih =>
    have same : imageList T (es.map Pattern.eraseBinderMetadata) = imageList T es := by
      rw [imageList_eq_map, imageList_eq_map, List.map_map]
      exact List.map_congr_left fun q hq => ih q hq
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, image, same]

theorem contributions_erase (T : Table) (r : Reception) (t : Pattern) :
    ∀ here, contributions T r here t.eraseBinderMetadata = contributions T r here t := by
  induction t using Pattern.inductionOn with
  | hbvar => intro; rfl
  | hfvar => intro; rfl
  | happly h xs ih =>
    intro here
    have spreadSame : ∀ (ys : List Pattern), (∀ q ∈ ys, ∀ here,
        contributions T r here q.eraseBinderMetadata = contributions T r here q) →
        ∀ i here, spread T r here i (ys.map Pattern.eraseBinderMetadata) = spread T r here i ys := by
      intro ys hys
      induction ys with
      | nil => intro _ _; rfl
      | cons y ys ihy =>
        intro i here
        rw [List.map_cons, spread, spread, hys y List.mem_cons_self,
          ihy (fun q hq => hys q (List.mem_cons_of_mem _ hq))]
    have imageSame := image_erase T (.apply h xs)
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map] at imageSame ⊢
    rw [contributions, contributions, List.length_map, imageSame, spreadSame xs ih]
  | hlambda n b _ =>
    intro here
    have := image_erase T (.lambda n b)
    simp only [Pattern.eraseBinderMetadata] at this ⊢
    rw [contributions, contributions, this]
  | hmultiLambda n ns b _ =>
    intro here
    have := image_erase T (.multiLambda n ns b)
    simp only [Pattern.eraseBinderMetadata] at this ⊢
    rw [contributions, contributions, this]
  | hsubst b x _ _ =>
    intro here
    have := image_erase T (.subst b x)
    simp only [Pattern.eraseBinderMetadata] at this ⊢
    rw [contributions, contributions, this]
  | hcollection k es rest _ =>
    intro here
    have := image_erase T (.collection k es rest)
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map] at this ⊢
    rw [contributions, contributions, this]

theorem spread_erase (T : Table) (r : Reception) (here : List ℕ) :
    ∀ (i : ℕ) (xs : List Pattern),
      spread T r here i (xs.map Pattern.eraseBinderMetadata) = spread T r here i xs
  | _, [] => rfl
  | i, x :: xs => by
    rw [List.map_cons, spread, spread, contributions_erase, spread_erase T r here (i + 1) xs]

theorem spreadSizes_erase (T : Table) (r : Reception) (here : List ℕ) :
    ∀ (i : ℕ) (xs : List Pattern),
      spreadSizes T r here i (xs.map Pattern.eraseBinderMetadata) = spreadSizes T r here i xs
  | _, [] => rfl
  | i, x :: xs => by
    rw [List.map_cons, spreadSizes, spreadSizes, contributions_erase,
      spreadSizes_erase T r here (i + 1) xs]

/-- **α-invariance.** Occurrences whose arguments differ only in binder display names receive
the same word. -/
theorem word_alpha (T : Table) (o o' : Occurrence) (reception : o.reception = o'.reception)
    (depth : o.depth = o'.depth) (fields : o.fields = o'.fields)
    (alpha : o.args.map Pattern.eraseBinderMetadata = o'.args.map Pattern.eraseBinderMetadata) :
    o.word T = o'.word T := by
  have all : o.all T = o'.all T := by
    unfold Occurrence.all
    rw [reception, ← spread_erase T o'.reception [] 0 o.args, alpha, spread_erase]
  have sizes : o.sizes T = o'.sizes T := by
    unfold Occurrence.sizes
    rw [reception, ← spreadSizes_erase T o'.reception [] 0 o.args, alpha, spreadSizes_erase]
  unfold Occurrence.word Occurrence.key Occurrence.members
  rw [all, sizes, reception, depth, fields]

/-! ## Weakening an open member -/

/-- **Binder shift.** A member weakened under one more binder around its collection, with its open
indices shifted, keeps its key. -/
theorem ckey_lift (d : ℕ) (t : Pattern) :
    ∀ k, ckey (d + 1) k (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars k 1 t) = ckey d k t := by
  induction t using Pattern.inductionOn with
  | hbvar i =>
    intro k
    by_cases h : i < k
    · simp [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ckey, h, Nat.not_le.mpr h]
    · have hk : k ≤ i := Nat.le_of_not_lt h
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ge_iff_le, hk, ↓reduceIte, ckey, h]
      have : ¬ i + 1 < k := by omega
      simp only [this, ↓reduceIte]
      by_cases near : i - k < d
      · have near' : i + 1 - k < d + 1 := by omega
        simp only [near, near', ↓reduceIte, List.cons.injEq, and_true, true_and]
        omega
      · have far : ¬ i + 1 - k < d + 1 := by omega
        simp only [near, far, ↓reduceIte, List.cons.injEq, and_true, true_and]
        omega
  | hfvar => intro; rfl
  | happly h xs ih =>
    intro k
    simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, ckey, ckeyEach_eq_map, List.map_map]
    congr 3
    exact List.map_congr_left fun q hq => ih q hq k
  | hlambda n b ih =>
    intro k
    simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ckey, ih (k + 1)]
  | hmultiLambda n ns b ih =>
    intro k
    simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ckey, ih (k + n)]
  | hsubst b x ihb ihx =>
    intro k
    simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ckey, ihb (k + 1), ihx k]
  | hcollection c es rest ih =>
    intro k
    have same : ckeyEach (d + 1) k
        (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList k 1 es) = ckeyEach d k es := by
      rw [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, ckeyEach_eq_map,
        ckeyEach_eq_map, List.map_map]
      exact List.map_congr_left fun q hq => ih q hq k
    simp only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars, ckey, same]

/-- Binder display names are not part of a key. -/
theorem ckey_erase (d : ℕ) (t : Pattern) : ∀ k, ckey d k t.eraseBinderMetadata = ckey d k t := by
  induction t using Pattern.inductionOn with
  | hbvar => intro; rfl
  | hfvar => intro; rfl
  | happly h xs ih =>
    intro k
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, ckey,
      ckeyEach_eq_map, List.map_map]
    congr 3
    exact List.map_congr_left fun q hq => ih q hq k
  | hlambda n b ih => intro k; simp only [Pattern.eraseBinderMetadata, ckey, ih (k + 1)]
  | hmultiLambda n ns b ih => intro k; simp only [Pattern.eraseBinderMetadata, ckey, ih (k + n)]
  | hsubst b x ihb ihx => intro k; simp only [Pattern.eraseBinderMetadata, ckey, ihb (k + 1), ihx k]
  | hcollection c es rest ih =>
    intro k
    have same : ckeyEach d k (es.map Pattern.eraseBinderMetadata) = ckeyEach d k es := by
      rw [ckeyEach_eq_map, ckeyEach_eq_map, List.map_map]
      exact List.map_congr_left fun q hq => ih q hq k
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, ckey, same]

/-- The receiving word of members below `d` binders, keyed structurally. -/
def keyedWord (kind : CollType) (d : ℕ) (members : List Pattern) (sizes : List ℕ)
    (fields : List Field) : Word :=
  word kind (fun k => ckey d 0 (members.getD k absent)) sizes fields

/-- **Weakening keeps the word**: members weakened under one more binder, with their open indices
shifted, receive the same word. -/
theorem keyedWord_lift (kind : CollType) (d : ℕ) (members : List Pattern) (sizes : List ℕ)
    (fields : List Field) :
    keyedWord kind (d + 1) (members.map (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 1))
        sizes fields = keyedWord kind d members sizes fields := by
  unfold keyedWord
  congr 1
  funext k
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases members[k]? with
  | none => rfl
  | some t => exact ckey_lift d t 0

/-! ## Replay of a binary bag step -/

/-- The word giving the pool positions `S` to the first argument and the rest to the second: a
mask over the sorted pool, then every remaining position. -/
def groupWord (p S : Pool) : Word :=
  (positions p).map (fun k => if k ∈ S then 1 else 0) ++ List.replicate (p \ S).card 1

theorem path_binary (p : Pool) (a b : Split) :
    (align .hashBag true binary p).path [a, b] =
      (positions p).map a.action ++ (positions a.rest).map b.action := by
  simp [align, Search.cons, field, atField, allGroups, groups, Search.stop]

theorem rest_eq {p : Pool} {a : Split} (union : a.picked ∪ a.rest = p)
    (apart : Disjoint a.picked a.rest) : a.rest = p \ a.picked := by
  ext k
  rw [Finset.mem_sdiff, ← union, Finset.mem_union]
  constructor
  · intro h
    exact ⟨Or.inr h, fun g => Finset.disjoint_left.mp apart g h⟩
  · rintro ⟨h | h, g⟩
    · exact absurd h g
    · exact h

theorem path_choice (p S : Pool) :
    (positions p).map (Split.action ⟨S, p \ S⟩) ++
        (positions (p \ S)).map (Split.action ⟨p \ S, ∅⟩) = groupWord p S := by
  unfold groupWord
  congr 1
  · refine List.map_congr_left fun k _ => ?_
    by_cases h : k ∈ S <;> simp [Split.action, h]
  · rw [List.eq_replicate_iff]
    refine ⟨by simp [positions], fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have inside : k ∈ p \ S := (Finset.mem_sort _).mp hk
    simp [Split.action, inside]

/-- **Reading a binary bag word.** A word reads the groups `S` and `R` exactly when `S` is a set
of pool positions, `R` is the rest, and the word is `groupWord p S`. -/
theorem receives_binary_iff (p S R : Pool) (ds : Word) :
    receives .hashBag binary p ds = some [S, R] ↔ S ⊆ p ∧ R = p \ S ∧ ds = groupWord p S := by
  unfold receives
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨as, h, e⟩
    obtain ⟨aligned, path⟩ := positions_iff.mp h
    match as, aligned, e, path with
    | [a, b], aligned, e, path =>
      have ha : a.picked ∪ a.rest = p ∧ (false = true ∨ Disjoint a.picked a.rest) :=
        aligned.1.1
      have hb : b.picked ∪ b.rest = a.rest ∧ (false = true ∨ Disjoint b.picked b.rest) :=
        aligned.2.1.1
      have closed : b.rest = ∅ := aligned.2.2.2 rfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      have restA := rest_eq ha.1 (ha.2.resolve_left Bool.false_ne_true)
      have pickedB : b.picked = p \ a.picked := by
        rw [← restA, ← hb.1, closed, Finset.union_empty]
      refine ⟨fun k hk => ha.1 ▸ Finset.mem_union_left _ hk, pickedB, ?_⟩
      rw [path, path_binary]
      obtain ⟨pa, ra⟩ := a
      obtain ⟨pb, rb⟩ := b
      simp only at restA pickedB closed
      subst restA pickedB closed
      exact path_choice p pa
  · rintro ⟨sub, rfl, rfl⟩
    refine ⟨[⟨S, p \ S⟩, ⟨p \ S, ∅⟩], positions_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · refine ⟨⟨⟨?_, Or.inr Finset.disjoint_sdiff⟩, fun h => absurd h (by decide)⟩,
        ⟨⟨Finset.union_empty _, Or.inr (Finset.disjoint_empty_right _)⟩,
          fun h => absurd h (by decide)⟩, rfl, fun _ => rfl⟩
      exact Finset.union_sdiff_of_subset sub
    · rw [path_binary]
      exact (path_choice p S).symm

/-- Replay of a binary bag step: the word reads two groups of pool positions that carry the given
multisets of members. -/
def Replays {α : Type} (p : Pool) (val : ℕ → α) (left right : Multiset α) (ds : Word) : Prop :=
  ∃ S R, receives .hashBag binary p ds = some [S, R] ∧ S.val.map val = left ∧
    R.val.map val = right

/-- **Replay accepts exactly the choices of positions carrying the arguments' members.** Equal
members give several choices; none is singled out. -/
theorem replays_iff {α : Type} (p : Pool) (val : ℕ → α) (left right : Multiset α)
    (ds : Word) :
    Replays p val left right ds ↔
      ∃ S ⊆ p, S.val.map val = left ∧ (p \ S).val.map val = right ∧ ds = groupWord p S := by
  constructor
  · rintro ⟨S, R, h, hl, hr⟩
    obtain ⟨sub, rfl, rfl⟩ := (receives_binary_iff p S R ds).mp h
    exact ⟨S, sub, hl, hr, rfl⟩
  · rintro ⟨S, sub, hl, hr, rfl⟩
    exact ⟨S, p \ S, (receives_binary_iff p S _ _).mpr ⟨sub, rfl, rfl⟩, hl, hr⟩

/-- Positions with the same members are the same positions, when members are pairwise distinct
on the pool. -/
theorem selection_unique {α : Type} [DecidableEq α] {p : Pool} {val : ℕ → α}
    (distinct : Set.InjOn val ↑p)
    {S S' : Pool} (sub : S ⊆ p) (sub' : S' ⊆ p) (same : S.val.map val = S'.val.map val) :
    S = S' := by
  have images : S.image val = S'.image val := by
    apply Finset.val_injective
    rw [Finset.image_val_of_injOn (distinct.mono (Finset.coe_subset.mpr sub)),
      Finset.image_val_of_injOn (distinct.mono (Finset.coe_subset.mpr sub')), same]
  have half (A B : Pool) (hA : A ⊆ p) (hB : B ⊆ p) (e : A.image val = B.image val) (k : ℕ)
      (hk : k ∈ A) : k ∈ B := by
    obtain ⟨k', hk', same⟩ := Finset.mem_image.mp (e ▸ Finset.mem_image_of_mem val hk)
    rwa [← distinct (Finset.coe_subset.mpr hB hk') (Finset.coe_subset.mpr hA hk) same]
  exact Finset.ext fun k => ⟨half S S' sub sub' images k, half S' S sub' sub images.symm k⟩

/-- With pairwise distinct members on the pool, at most one word replays. -/
theorem replays_unique {α : Type} [DecidableEq α] {p : Pool} {val : ℕ → α}
    (distinct : Set.InjOn val ↑p)
    {left right : Multiset α} {ds es : Word} (h : Replays p val left right ds)
    (g : Replays p val left right es) : ds = es := by
  obtain ⟨S, sub, hl, -, rfl⟩ := (replays_iff p val left right ds).mp h
  obtain ⟨S', sub', hl', -, rfl⟩ := (replays_iff p val left right es).mp g
  rw [selection_unique distinct sub sub' (hl.trans hl'.symm)]

/-! ## The emitted word replays -/

/-- The key at each receiving position of a bag. -/
def bagPool (key : ℕ → List ℕ) (n : ℕ) (r : ℕ) : List ℕ := key ((bagOrder key n).getD r 0)

theorem rank_lt {xs : List ℕ} {k : ℕ} (hk : k ∈ xs) : xs.idxOf k < xs.length :=
  List.idxOf_lt_length_iff.mpr hk

theorem at_rank {xs : List ℕ} {k : ℕ} (hk : k ∈ xs) : xs.getD (xs.idxOf k) 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (rank_lt hk), Option.getD_some]
  exact List.getElem_idxOf (rank_lt hk)

theorem ranks_injOn (xs : List ℕ) : Set.InjOn xs.idxOf {k | k ∈ xs} :=
  fun _ ha _ _ e => (List.idxOf_inj ha).mp e

/-- The ranks of the occurrences fill the pool. -/
theorem ranks_image (key : ℕ → List ℕ) (n : ℕ) :
    (Finset.range n).image (bagOrder key n).idxOf = Finset.range n := by
  have perm := bagOrder_perm key n
  have len : (bagOrder key n).length = n := by rw [perm.length_eq, List.length_range]
  have mem (k : ℕ) : k ∈ bagOrder key n ↔ k < n := by
    rw [perm.mem_iff, List.mem_range]
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr
      (lt_of_lt_of_eq (rank_lt ((mem k).mpr (Finset.mem_range.mp hk))) len)
  · rw [Finset.card_image_of_injOn]
    intro a ha b hb e
    exact ranks_injOn _ ((mem a).mpr (Finset.mem_range.mp ha)) ((mem b).mpr (Finset.mem_range.mp hb)) e

/-- The members at the ranks of a set of occurrences are their members. -/
theorem members_at_ranks (key : ℕ → List ℕ) (n : ℕ) (s : Pool) (sub : s ⊆ Finset.range n) :
    (s.image (bagOrder key n).idxOf).val.map (bagPool key n) = s.val.map key := by
  have mem (k : ℕ) (hk : k ∈ s) : k ∈ bagOrder key n := by
    rw [(bagOrder_perm key n).mem_iff, List.mem_range]
    exact Finset.mem_range.mp (sub hk)
  rw [Finset.image_val_of_injOn (fun a ha b hb e => ranks_injOn _ (mem a ha) (mem b hb) e),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun k hk => congrArg key (at_rank (mem k hk))

/-- **The emitted word replays with the carried members**: the first argument's occurrences
`0, …, l - 1` and the second's `l, …, l + r - 1`. -/
theorem word_replays (key : ℕ → List ℕ) (l r : ℕ) :
    Replays (Finset.range (l + r)) (bagPool key (l + r)) ((Finset.range l).val.map key)
      (((Finset.range (l + r)).filter (l ≤ ·)).val.map key) (word .hashBag key [l, r] binary) := by
  have total : [l, r].sum = l + r := by simp
  have carried := (carries_iff_word .hashBag key [l, r] binary
    (word .hashBag key [l, r] binary)).mpr ⟨?_, rfl⟩
  · unfold CarriesWord at carried
    rw [over_range, total] at carried
    have pool : (placement .hashBag key (l + r)).pool (Finset.range (l + r)) =
        Finset.range (l + r) := by
      change (Finset.range (l + r)).image (bagOrder key (l + r)).idxOf ∪ ∅ = Finset.range (l + r)
      rw [Finset.union_empty, ranks_image]
    rw [pool] at carried
    have firstPart :
        (Finset.range (l + r)).filter (fun i => fieldOf [l, r] i = 0) = Finset.range l := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨hk, h⟩
        rw [fieldOf_pair l r k hk] at h
        split_ifs at h with c
        · exact c
      · intro hk
        refine ⟨by omega, ?_⟩
        rw [fieldOf_pair l r k (by omega)]
        simp [hk]
    have secondPart :
        (Finset.range (l + r)).filter (fun i => fieldOf [l, r] i = 1) =
          (Finset.range (l + r)).filter (l ≤ ·) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, h⟩
        rw [fieldOf_pair l r k hk] at h
        split_ifs at h with c
        exact ⟨hk, Nat.le_of_not_lt c⟩
      · rintro ⟨hk, h⟩
        refine ⟨hk, ?_⟩
        rw [fieldOf_pair l r k hk]
        simp [Nat.not_lt.mpr h]
    refine ⟨_, _, carried, ?_, ?_⟩
    · change (((Finset.range (l + r)).filter (fun i => fieldOf [l, r] i = 0)).image
        (bagOrder key (l + r)).idxOf).val.map (bagPool key (l + r)) = _
      rw [firstPart]
      exact members_at_ranks key (l + r) _ (Finset.range_subset_range.mpr (Nat.le_add_right l r))
    · change (((Finset.range (l + r)).filter (fun i => fieldOf [l, r] i = 1)).image
        (bagOrder key (l + r)).idxOf).val.map (bagPool key (l + r)) = _
      rw [secondPart]
      exact members_at_ranks key (l + r) _ (Finset.filter_subset _ _)
  · exact .cons (fun h => absurd h (by decide)) (.cons (fun h => absurd h (by decide)) .nil)

/-- Replay is unchanged by an injective change of the members' values on the pool and in the
arguments together, the positions staying fixed. A stage map that changes the receiving order
also moves the positions; there the word is recomputed at the receiving stage. -/
theorem replays_map {α β : Type} {p : Pool} {val : ℕ → α} {g : α → β}
    (injective : Function.Injective g) {left right : Multiset α} {ds : Word} :
    Replays p (g ∘ val) (left.map g) (right.map g) ds ↔ Replays p val left right ds := by
  unfold Replays
  refine exists_congr fun S => exists_congr fun R => and_congr_right fun _ => ?_
  rw [← Multiset.map_map, ← Multiset.map_map, (Multiset.map_injective injective).eq_iff,
    (Multiset.map_injective injective).eq_iff]

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins
