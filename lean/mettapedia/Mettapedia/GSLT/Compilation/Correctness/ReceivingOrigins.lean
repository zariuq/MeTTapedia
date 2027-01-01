module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingWords
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public import Mettapedia.OSLF.MeTTaIL.PatternLexOrder
public import Mettapedia.OSLF.MeTTaIL.Substitution
public import Mathlib.Data.List.Sort

/-!
# Receiving collections, read from the declarations

A module replaces a binary operation by a collection constructor (`P => Bag . xs:HashBag(T)`).
How the constructor receives the arguments of an application is fixed by the elaborated target
language, not by the source equations directly: the module elaboration declares an algebra for
the constructor (`ModuleSource.declareAlgebras`) only when it is bare, has a binary origin, the
equations state associativity and a single unit (on both sides for a vector), and no other
constructor has its collection kind. A constructor that keeps its label, by `![wrapped]` or
because another constructor shares its carrier, has none. `receptionOf` reads the constructor
and its algebra from the elaborated language (`Reception`); `table` pairs the replaced labels of
a route (`routeOf`) with them.

* **Members** (`contribute`). A term contributes members to a collection of its reception: when
  the constructor folds, a nested collection of the same constructor contributes its own
  members, the unit contributes none, and any other term contributes itself; these laws act per
  constructor, so a unit shared with another constructor, or a collection of another
  constructor, is a member. A constructor without an algebra receives every term as one member.
  A folding collection with one member is that member (`collapse`).
* **Keys** (`ckey`). Members are compared by a structural key: bound variables of the binders
  around the collection first, outermost first; then a member's own bound variables; then names
  by their characters, a prefix first; applications by their head and then their arguments;
  bags and sets by their sorted members. Binder display names play no part (`ckey_erase`), and
  weakening an open member under one more binder keeps its key (`ckey_lift`).
* **Placement** (`placement`). The members sorted by their keys, keeping source order among
  equal keys, give the bag placement (`bagOrder`); a set places equal members at one position
  (`setRank`); a vector keeps source order.

Which occurrence each member comes from, and how proofs descend along it, is in
`ReceivingOrigins.Descent`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (ser lexLe lexLe_refl lexLe_total lexLe_trans)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing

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
def receptionOf (language : LanguageDef.Source) (label : String) : Option Reception :=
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
def table (replaced : List (String × String)) (target : LanguageDef.Source) : Table :=
  fun h => (replaced.lookup h).bind (receptionOf target)

/-- The renamings of a route's replacements: a replaced label whose new constructor is not a
collection constructor of the target, such as a constant `A => Last`. -/
def renameOf (replaced : List (String × String)) (target : LanguageDef.Source) : String → String :=
  fun h => match replaced.lookup h with
    | some l => if (receptionOf target l).isSome then h else l
    | none => h

/-- **The field of an argument of a rule's collection pattern**, read from the declaration, for a
site received by `r`: a variable reads the field of `r`; a nested application of the same folding
constructor is spliced, so it reads a group; an application of another folding constructor is a
nested collection; any other argument, such as `Tag(x)` or a constant, reads one member. -/
def templateField (T : Table) (r : Reception) : Pattern → Field
  | .fvar _ => r.field
  | .apply h xs =>
    match T h with
    | some r' =>
      if r' = r ∧ r.folds = true ∧ xs.length = 2 then .group
      else if r'.folds = true then .nested else .member
    | none => .member
  | _ => .member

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

/-! ## Members of a receiving collection -/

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

mutual

/-- **The members a term contributes** to a collection of `r`. When `r` folds, a collection of
`r` contributes the contributions of its members, and the unit contributes none; any other term
contributes itself. -/
def contribute (r : Reception) : Pattern → List Pattern
  | .apply h [.collection k es none] =>
    if r.folds ∧ h = r.label ∧ k = r.kind then contributeAll r es
    else [.apply h [.collection k es none]]
  | v => if r.folds ∧ unitTerm r = some v then [] else [v]
termination_by structural t => t

/-- The contributions of a list of terms, in order. -/
def contributeAll (r : Reception) : List Pattern → List Pattern
  | [] => []
  | e :: es => contribute r e ++ contributeAll r es
termination_by structural es => es

end

theorem contributeAll_eq_flatMap (r : Reception) :
    ∀ es : List Pattern, contributeAll r es = es.flatMap (contribute r)
  | [] => rfl
  | e :: es => by rw [contributeAll, contributeAll_eq_flatMap r es, List.flatMap_cons]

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

/-- The folding reception, among `rs`, of a collection with head `h` and kind `k`. -/
def foldingReception (rs : List Reception) (h : String) (k : CollType) : Option Reception :=
  rs.find? fun r => r.folds && r.label == h && r.kind == k

/-- An application whose arguments are in normal form: a collection of a folding reception among
`rs` is spliced, freed of the unit, arranged and collapsed (`assemble`); any other application
keeps its shape. -/
def normalizeApply (rs : List Reception) (h : String) : List Pattern → Pattern
  | [.collection k es none] =>
    match foldingReception rs h k with
    | some r => assemble r (contributeAll r es)
    | none => .apply h [.collection k es none]
  | xs => .apply h xs

mutual

/-- **The normal form of a term under the declared receptions `rs`**, innermost first: the
members of a collection of a folding reception are put in normal form, collections of the same
reception are spliced, the unit is dropped, and the members are arranged and collapsed. Every
other term keeps its shape, with its subterms in normal form. -/
def normalize (rs : List Reception) : Pattern → Pattern
  | .apply h xs => normalizeApply rs h (normalizeAll rs xs)
  | .lambda n body => .lambda n (normalize rs body)
  | .multiLambda n xs body => .multiLambda n xs (normalize rs body)
  | .subst body value => .subst (normalize rs body) (normalize rs value)
  | .collection k es rest => .collection k (normalizeAll rs es) rest
  | .bvar i => .bvar i
  | .fvar x => .fvar x
termination_by structural t => t

/-- The normal forms of a list of terms. -/
def normalizeAll (rs : List Reception) : List Pattern → List Pattern
  | [] => []
  | e :: es => normalize rs e :: normalizeAll rs es
termination_by structural es => es

end

theorem normalizeApply_nil (h : String) (xs : List Pattern) : normalizeApply [] h xs = .apply h xs := by
  unfold normalizeApply
  split <;> rfl

mutual

/-- Without declared receptions every term is in normal form. -/
theorem normalize_nil : ∀ t : Pattern, normalize [] t = t
  | .apply h xs => by rw [normalize, normalizeAll_nil xs, normalizeApply_nil]
  | .lambda n body => by rw [normalize, normalize_nil body]
  | .multiLambda n xs body => by rw [normalize, normalize_nil body]
  | .subst body value => by rw [normalize, normalize_nil body, normalize_nil value]
  | .collection k es rest => by rw [normalize, normalizeAll_nil es]
  | .bvar _ => rfl
  | .fvar _ => rfl
termination_by structural t => t

theorem normalizeAll_nil : ∀ es : List Pattern, normalizeAll [] es = es
  | [] => rfl
  | e :: es => by rw [normalizeAll, normalize_nil e, normalizeAll_nil es]
termination_by structural es => es

end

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

/-! ## Placement -/

/-- The members sorted by their keys, keeping source order among equal keys. -/
def bagOrder (key : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  sortBy (fun i j => lexLe (key i) (key j)) (List.range n)

/-- The distinct keys, in order. -/
def distinctKeys (key : ℕ → List ℕ) (n : ℕ) : List (List ℕ) :=
  squeeze (sortBy lexLe ((List.range n).map key))

/-- The receiving position of a member of a set: the rank of its key. -/
def setRank (key : ℕ → List ℕ) (n : ℕ) (k : ℕ) : ℕ := (distinctKeys key n).idxOf (key k)

/-- **Where each member lands**: a bag sorts the members stably by their keys, a set ranks their
distinct keys, a vector keeps them in order. -/
def placement : CollType → (ℕ → List ℕ) → ℕ → Placement
  | .hashBag, key, n => bagPlacement (bagOrder key n)
  | .hashSet, key, n => ⟨setRank key n, ∅⟩
  | .vec, _, _ => Placement.identity

theorem bagOrder_perm (key : ℕ → List ℕ) (n : ℕ) : (bagOrder key n).Perm (List.range n) :=
  sortBy_perm _ _

theorem bagOrder_finset (key : ℕ → List ℕ) (n : ℕ) :
    (bagOrder key n).toFinset = Finset.range n := by
  ext k
  rw [List.mem_toFinset, (bagOrder_perm key n).mem_iff, List.mem_range, Finset.mem_range]

/-- The member read past the end of a list of members: a closed term, so that its key does not
depend on the binders around the collection. -/
def absent : Pattern := .fvar ""

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins
