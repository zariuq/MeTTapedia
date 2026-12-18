module

public import Mettapedia.GSLT.Control.OperationImages
public import Mathlib.Data.List.NodupEquivFin
meta import Mettapedia.GSLT.Control.OperationImages

/-!
# Origins of parameter occurrences in higher-order interpretations

Evaluate an interpretation on a term whose ambient occurrences have
been separated into distinct variables. Substituting back gives the
ordinary interpretation. A receiving occurrence therefore determines
a unique source occurrence, even if several source leaves used the same
parameter. The converse relation permits copying and erasure.

The address uses the unnormalized binding tree. A later quotient of
a collection can merge several such contributions. Local variables
under a binder are excluded from the ambient positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SyntaxAction.Occurrences

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment lift substitute)
open Substitution (liftBVars)
open OperatorTemplates (Action term compose)

abbrev Address := List ℕ

def outer (n i : ℕ) : Option ℕ :=
  if i < n then none else some (i - n)

/-- Follow a syntactic address. Return an ambient slot only for a
variable whose binder lies outside the expression. -/
def slot : Address → Pattern → Option ℕ
  | [], .bvar i => some i
  | i :: p, .apply _ xs | i :: p, .collection _ xs _ => xs[i]?.bind (slot p)
  | 0 :: p, .lambda _ t | 0 :: p, .subst t _ => (slot p t).bind (outer 1)
  | 0 :: p, .multiLambda n _ t => (slot p t).bind (outer n)
  | 1 :: p, .subst _ t => slot p t
  | _, _ => none

abbrev Mark := Address → ℕ → ℕ

def enter (c : Mark) (index n : ℕ) : Mark :=
  fun p i => if i < n then i else c (index :: p) (i - n) + n

/-- Distinguish the ambient leaves even when the argument they
refer to is the same. Local binders and their names are untouched. -/
def mark (c : Mark) (t : Pattern) : Pattern :=
  match t with
  | .bvar i => .bvar (c [] i)
  | .fvar x => .fvar x
  | .apply name xs => .apply name (xs.attach.mapIdx fun i x => mark (enter c i 0) x.val)
  | .lambda name b => .lambda name (mark (enter c 0 1) b)
  | .multiLambda n names b => .multiLambda n names (mark (enter c 0 n) b)
  | .subst b x => .subst (mark (enter c 0 1) b) (mark (enter c 1 0) x)
  | .collection k xs rest => .collection k (xs.attach.mapIdx fun i x => mark (enter c i 0) x.val) rest
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_trivial | (have := List.sizeOf_lt_of_mem x.property; simp; omega)

private theorem up (c : Mark) (j n i : ℕ) (p : Address) :
    outer n (enter c j n p i) = (outer n i).map (c (j::p)) := by
  by_cases h : i < n <;> simp [enter,outer,h]

private theorem atBinder (c : Mark) (j n : ℕ) (p : Address) (r : Option ℕ) :
    (r.map (enter c j n p)).bind (outer n) = (r.bind (outer n)).map (c (j::p)) := by
  cases r
  · rfl
  · exact up ..

theorem slot_mark (c : Mark) (p : Address) (t : Pattern) :
    slot p (mark c t) = (slot p t).map (c p) := by
  induction t using Pattern.inductionOn generalizing c p with
  | hbvar | hfvar => cases p <;> simp [mark,slot]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    match p with
    | [] | (_+1)::_ => simp [mark,slot]
    | 0::p => rw [mark,slot,slot,ih]; exact atBinder ..
  | hsubst _ _ a b =>
    match p with
    | [] | (_+2)::_ => simp [mark,slot]
    | 0::p => rw [mark,slot,slot,a]; exact atBinder ..
    | 1::p => rw [mark,slot,slot,b]; rfl
  | happly _ xs ih | hcollection _ xs _ ih =>
    cases p with
    | nil => simp [mark,slot]
    | cons i p =>
      rw [mark,slot,slot]
      by_cases inside : i < xs.length
      · rw [List.getElem?_eq_getElem (by simpa using inside),List.getElem?_eq_getElem inside]
        simp only [List.getElem_mapIdx,List.getElem_attach]
        exact ih _ (List.getElem_mem inside) (enter c i 0) p
      · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside),
            List.getElem?_eq_none (Nat.le_of_not_gt inside)]
        rfl

private theorem enter_comp (c d : Mark) (j n : ℕ) :
      (fun p i => enter d j n p (enter c j n p i)) = enter (fun p i => d p (c p i)) j n := by
  funext p i
  by_cases h : i < n <;> simp [enter,h]

theorem mark_comp (c d : Mark) (t : Pattern) :
    mark d (mark c t) = mark (fun p i => d p (c p i)) t := by
  induction t using Pattern.inductionOn generalizing c d with
  | hbvar | hfvar => simp [mark]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [mark,mark,mark,ih,enter_comp]
  | hsubst _ _ a b => rw [mark,mark,mark,a,b,enter_comp,enter_comp]
  | happly _ xs ih | hcollection _ xs _ ih =>
    rw [mark,mark,mark]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h _
      simp only [List.getElem_mapIdx,List.getElem_attach]
      rw [ih _ (List.getElem_mem (by simpa using h)),enter_comp]

def uniform (f : ℕ → ℕ) : Mark := fun _ => f

theorem uniform_eq (f : ℕ → ℕ) (t : Pattern) :
    mark (uniform f) t = substitute (Pattern.bvar ∘ f) t := by
  induction t using Pattern.inductionOn generalizing f with
  | hbvar | hfvar => simp [mark,substitute,uniform]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [mark,substitute]
    congr 1
    refine (ih (enter (uniform f) 0 _ [])).trans ?_
    congr 1
    funext i
    simp [enter,lift,uniform,liftBVars,apply_ite Pattern.bvar]
  | hsubst _ _ a b =>
    rw [mark,substitute]
    erw [a (enter (uniform f) 0 1 []),b f]
    congr 2
    funext i
    simp [enter,lift,uniform,liftBVars,apply_ite Pattern.bvar]
  | happly _ xs ih | hcollection _ xs _ ih =>
    rw [mark,substitute,ContextSubstitution.substituteList_eq_map]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h _
      simp only [List.getElem_mapIdx,List.getElem_attach,List.getElem_map]
      exact ih _ (List.getElem_mem (by simpa using h)) f

/-- Agreement at the leaves actually present suffices. -/
theorem mark_congr {t : Pattern} {c d : Mark}
    (h : ∀ p i, slot p t = some i → c p i = d p i) : mark c t = mark d t := by
  induction t using Pattern.inductionOn generalizing c d with
  | hfvar => simp [mark]
  | hbvar i => rw [mark,mark,h [] i (by simp [slot])]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [mark,mark]
    congr 1
    apply ih
    intro p i atIndex
    unfold enter
    split
    · rfl
    · refine congrArg (· + _) (h (0::p) _ ?_)
      rw [slot,atIndex]
      simp [outer]; omega
  | hsubst _ _ a b =>
    rw [mark,mark]
    congr 1
    · apply a
      intro p i atIndex
      unfold enter
      split
      · rfl
      · refine congrArg (· + _) (h (0::p) _ ?_)
        rw [slot,atIndex]
        simp [outer]; omega
    · apply b
      exact fun p i atIndex => h (1::p) i (by rw [slot];exact atIndex)
  | happly _ xs ih | hcollection _ xs _ ih =>
    rw [mark,mark]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i inside _
      simp only [List.getElem_mapIdx,List.getElem_attach]
      have lt : i < xs.length := by simpa using inside
      apply ih _ (List.getElem_mem lt)
      intro p j atIndex
      exact h (i::p) j (by rw [slot,List.getElem?_eq_getElem lt];exact atIndex)

variable {f g : Pattern → Pattern}

theorem commutes (h : SyntaxAction f) (u : ℕ → ℕ) (t : Pattern) :
    f (mark (uniform u) t) = mark (uniform u) (f t) := by
  rw [uniform_eq,uniform_eq,h.substituteAt]
  congr 1
  funext i
  exact h.indexAt _

/-- Each position is an independent parameter of the same shape. -/
def separate (t : Pattern) := mark (fun p _ => Encodable.encode p) t

def original (t : Pattern) (n : ℕ) : ℕ :=
  ((Encodable.decode n : Option Address).bind (fun p => slot p t)).getD 0

theorem original_at {p : Address} {t : Pattern} {i : ℕ} (hit : slot p t = some i) :
    original t (Encodable.encode p) = i := by
  simp [original,hit]

theorem recover (t : Pattern) : mark (uniform (original t)) (separate t) = t := by
  rw [separate,mark_comp]
  calc
    _ = mark (uniform id) t := mark_congr (fun _ _ h => original_at h)
    _ = t := (uniform_eq id t).trans (ContextSubstitution.substitute_id t)

theorem separate_mark (t : Pattern) (c : Mark) : separate (mark c t) = separate t :=
  mark_comp c (fun p _ => Encodable.encode p) t

/-- Changing the value assigned to an absent leaf has no effect.
This argument applies to every substitution-preserving syntax action,
independently of its choice of templates. -/
theorem origin (h : SyntaxAction f) {t : Pattern} {p : Address} {i : ℕ}
    (used : slot p (f t) = some i) : ∃ q, slot q t = some i := by
  by_contra absent
  let change := fun k : ℕ => if k = i then i+1 else k
  have fixed : mark (uniform change) t = t := by
    refine (mark_congr (d := uniform id) ?_).trans
      ((uniform_eq id t).trans (ContextSubstitution.substitute_id t))
    intro q j atIndex
    have ne : j ≠ i := fun e => absent ⟨q,atIndex.trans (congrArg some e)⟩
    exact ite_eq_right ne
  have same := commutes h change t
  rw [fixed] at same
  have eq := congrArg (slot p) same
  rw [slot_mark,used] at eq
  simp [uniform,change] at eq

/-- Residuals are directed from the receiving position back to its
unique source occurrence. Several positions can cite the same source. -/
def From (f : Pattern → Pattern) (t : Pattern) (x y : Address) :=
  slot y (f (separate t)) = some (Encodable.encode x)

theorem unique {t : Pattern} {x x' y : Address} (a : From f t x y) (b : From f t x' y) : x = x' :=
  Encodable.encode_injective (Option.some.inj (a.symm.trans b))

theorem lives {t : Pattern} {x y : Address} (h : SyntaxAction f) (a : From f t x y) :
    ∃ i, slot x t = some i ∧ slot y (f t) = some i := by
  obtain ⟨p,hp⟩ := origin h a
  rw [separate,slot_mark] at hp
  obtain ⟨i,hi,e⟩ := Option.map_eq_some_iff.mp hp
  obtain rfl := Encodable.encode_injective e
  refine ⟨i,hi,?_⟩
  have eq := commutes h (original t) (separate t)
  rw [recover] at eq
  unfold From at a
  rw [eq,slot_mark,a,Option.map_some]
  exact congrArg some (original_at hi)

theorem covered (h : SyntaxAction f) {t : Pattern} {y : Address} {i : ℕ}
    (hit : slot y (f t) = some i) : ∃ x, From f t x y := by
  have eq := commutes h (original t) (separate t)
  rw [recover] at eq
  rw [eq,slot_mark] at hit
  obtain ⟨k,used,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨x,originating⟩ := origin h used
  rw [separate,slot_mark] at originating
  obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp originating
  exact ⟨x,used.trans (congrArg some e.symm)⟩

theorem identity {t : Pattern} {x y : Address} :
    From id t x y ↔ x = y ∧ (slot y t).isSome := by
  simp only [From,id_eq,separate,slot_mark]
  cases slot y t <;> simp [Encodable.encode_injective.eq_iff,eq_comm]

/-- At each live leaf the address computation for a composite agrees
with the two address computations in reverse order. -/
theorem follow (h : SyntaxAction f) (k : SyntaxAction g) {t : Pattern} {x y z : Address}
    (b : From g (f t) y z) : From (g ∘ f) t x z ↔ From f t x y := by
  let m := f (separate t)
  have project : f t = mark (uniform (original t)) m := by
    have eq := commutes h (original t) (separate t)
    rwa [recover] at eq
  obtain ⟨i,atY,_⟩ := lives k b
  rw [project,slot_mark] at atY
  obtain ⟨n,index,_⟩ := Option.map_eq_some_iff.mp atY
  unfold From at b
  rw [project,separate_mark] at b
  change slot z (g m) = some (Encodable.encode x) ↔ slot y m = some (Encodable.encode x)
  have seen := commutes k (original m) (separate m)
  rw [recover] at seen
  rw [seen,slot_mark,b,index,Option.map_some]
  change some (original m (Encodable.encode y)) = _ ↔ _
  rw [original_at index]

theorem composite (h : SyntaxAction f) (k : SyntaxAction g) {t : Pattern} {x z : Address} :
    From (g ∘ f) t x z ↔ ∃ y, From f t x y ∧ From g (f t) y z := by
  constructor
  · intro a
    obtain ⟨i,_,hit⟩ := lives (h.comp k) a
    obtain ⟨y,b⟩ := covered k hit
    exact ⟨y,(follow h k b).mp a,b⟩
  · rintro ⟨y,a,b⟩
    exact (follow h k b).mpr a

def read (f : Pattern → Pattern) (t : Pattern) (y : Address) : Option Address :=
  (slot y (f (separate t))).bind Encodable.decode

theorem read_iff (h : SyntaxAction f) {t : Pattern} {x y : Address} :
    read f t y = some x ↔ From f t x y := by
  unfold read From
  constructor
  · intro found
    obtain ⟨n,here,d⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨q,hq⟩ := origin h here
    rw [separate,slot_mark] at hq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hq
    simp at d
    rwa [← d]
  · intro found
    simp [found]

theorem read_comp (h : SyntaxAction f) (k : SyntaxAction g) (t : Pattern) (z : Address) :
    read (g ∘ f) t z = (read g (f t) z).bind (read f t) := by
  apply Option.ext
  intro x
  simp only [read_iff (h.comp k),composite h k,Option.bind_eq_some_iff,
    read_iff h,read_iff k,and_comm]

theorem templates_comp (a b : Action) (t : Pattern) (z : Address) :
    read (term (compose a b)) t z =
      (read (term b) (term a t) z).bind (read (term a) t) := by
  have eq : term (compose a b) = term b ∘ term a := funext (OperatorTemplates.applied a b)
  rw [eq,read_comp (templates a) (templates b)]

#print axioms templates_comp
#print axioms lives
#print axioms covered

/-- The order follows the native child order. Binder bodies use child
zero. An explicit substitution's replacement is child one. -/
def leaves (t : Pattern) : List Address :=
  match t with
  | .bvar _ => [[]]
  | .fvar _ => []
  | .apply _ xs | .collection _ xs _ =>
    (xs.attach.mapIdx fun i x => (leaves x.val).map (i :: ·)).flatten
  | .lambda _ b | .multiLambda _ _ b => (leaves b).map (0 :: ·)
  | .subst b x => (leaves b).map (0 :: ·) ++ (leaves x).map (1 :: ·)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_trivial | (have := List.sizeOf_lt_of_mem x.property; simp; omega)

theorem includes {p : Address} {t : Pattern} {i : ℕ} (hit : slot p t = some i) :
    p ∈ leaves t := by
  induction t using Pattern.inductionOn generalizing p i with
  | hbvar | hfvar => cases p <;> simp_all [slot,leaves]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    match p with
    | [] | (_+1)::_ => simp [slot] at hit
    | 0::p =>
      rw [slot] at hit
      obtain ⟨_,atChild,_⟩ := Option.bind_eq_some_iff.mp hit
      rw [leaves]
      exact List.mem_map_of_mem (ih atChild)
  | hsubst _ _ a b =>
    match p with
    | [] | (_+2)::_ => simp [slot] at hit
    | 0::p =>
      rw [slot] at hit
      obtain ⟨_,atChild,_⟩ := Option.bind_eq_some_iff.mp hit
      rw [leaves]
      exact List.mem_append_left _ (List.mem_map_of_mem (a atChild))
    | 1::p =>
      rw [slot] at hit
      rw [leaves]
      exact List.mem_append_right _ (List.mem_map_of_mem (b hit))
  | happly _ xs ih | hcollection _ xs _ ih =>
    cases p with
    | nil => simp [slot] at hit
    | cons j p =>
      rw [slot] at hit
      obtain ⟨x,atJ,inside⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp atJ
      rw [leaves]
      refine List.mem_flatten.mpr ⟨_,List.mem_mapIdx.mpr ⟨j,by simpa using lt,rfl⟩,?_⟩
      simp only [List.getElem_attach]
      exact List.mem_map_of_mem (ih _ (List.getElem_mem lt) inside)

def live (t : Pattern) : List Address := ((leaves t).filter fun p => (slot p t).isSome).dedup

theorem mem_live (p : Address) (t : Pattern) :
    p ∈ live t ↔ (slot p t).isSome := by
  rw [live,List.mem_dedup,List.mem_filter]
  exact ⟨And.right,fun h => ⟨(Option.isSome_iff_exists.mp h).elim fun _ e => includes e,h⟩⟩

abbrev Leaf (t : Pattern) := {p // p ∈ live t}

def index (t : Pattern) : Fin (live t).length ≃ Leaf t :=
  List.Nodup.getEquiv (live t) (List.nodup_dedup _)

def parent (h : SyntaxAction f) (t : Pattern) (y : Leaf (f t)) : Leaf t := by
  have someValue : (read f t y.val).isSome := by
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ((mem_live ..).mp y.property)
    obtain ⟨x,e⟩ := covered h hit
    exact Option.isSome_iff_exists.mpr ⟨x,(read_iff h).mpr e⟩
  refine ⟨(read f t y.val).get someValue,?_⟩
  have fromSource := (read_iff h).mp (Option.some_get someValue).symm
  obtain ⟨i,atX,_⟩ := lives h fromSource
  exact (mem_live ..).mpr (Option.isSome_iff_exists.mpr ⟨i,atX⟩)

theorem at_parent (h : SyntaxAction f) (t : Pattern) (y : Leaf (f t)) :
    read f t y.val = some (parent h t y).val :=
  (Option.some_get _).symm

theorem parent_identity (t : Pattern) (y : Leaf t) : parent SyntaxAction.identity t y = y := by
  apply Subtype.ext
  exact (identity.mp ((read_iff SyntaxAction.identity).mp (at_parent _ t y))).1

theorem parent_comp (h : SyntaxAction f) (k : SyntaxAction g) (t : Pattern) (z : Leaf (g (f t))) :
    parent (h.comp k) t z = parent h t (parent k (f t) z) := by
  apply Subtype.ext
  apply Option.some.inj
  rw [← at_parent,← at_parent,read_comp h k,at_parent k (f t) z]
  rfl

#print axioms parent_comp

/-- The selected subexpression and the number of binders crossed. -/
def focus : Address → Pattern → Option (ℕ × Pattern)
  | [], t => some (0,t)
  | i :: p, .apply _ xs | i :: p, .collection _ xs _ => xs[i]?.bind (focus p)
  | 0 :: p, .lambda _ t | 0 :: p, .subst t _ =>
    (focus p t).map fun z => (1 + z.1,z.2)
  | 0 :: p, .multiLambda n _ t => (focus p t).map fun z => (n + z.1,z.2)
  | 1 :: p, .subst _ t => focus p t
  | _, _ => none

private theorem through_binder {i j : ℕ} (a : Assignment) (n r : ℕ)
    (out : outer n i = some j) :
    liftBVars 0 r (lift n a i) = liftBVars 0 (n+r) (a j) := by
  unfold outer at out
  split at out
  · contradiction
  · rename_i h
    obtain rfl := Option.some.inj out
    have eq := congrFun (ContextSubstitution.lift_lift r n a) (i+r)
    rw [lift,ite_eq_right (by omega),Nat.add_sub_cancel] at eq
    conv at eq => rhs; rw [lift,ite_eq_right (by omega)]
    rwa [show i+r-(n+r) = i-n by omega] at eq

private theorem focus_binder {p : Address} {t : Pattern} {n i : ℕ} (σ : Assignment)
    (ih : ∀ a {u : Address} {k : ℕ}, slot u t = some k →
      ∃ r, focus u (substitute a t) = some (r,liftBVars 0 r (a k)))
    (hit : (slot p t).bind (outer n) = some i) :
    ∃ r, (focus p (substitute (lift n σ) t)).map (fun z => (n+z.1,z.2)) =
      some (r,liftBVars 0 r (σ i)) := by
  obtain ⟨k,inside,out⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,found⟩ := ih (lift n σ) inside
  rw [found,Option.map_some,through_binder σ n r out]
  exact ⟨_,rfl⟩

theorem focus_substitute (σ : Assignment) {t : Pattern} {p : Address} {i : ℕ}
    (atIndex : slot p t = some i) :
    ∃ n, focus p (substitute σ t) = some (n,liftBVars 0 n (σ i)) := by
  induction t using Pattern.inductionOn generalizing σ p i with
  | hbvar j =>
    cases p with
    | nil =>
      simp [slot] at atIndex
      subst j
      exact ⟨0,by simp [focus,substitute,Substitution.liftBVars_zero]⟩
    | cons => simp [slot] at atIndex
  | hfvar => cases p <;> simp [slot] at atIndex
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    match p with
    | [] | (_+1)::_ => simp [slot] at atIndex
    | 0::p =>
      rw [slot] at atIndex
      rw [substitute,focus]
      exact focus_binder σ ih atIndex
  | hsubst _ _ a b =>
    match p with
    | [] | (_+2)::_ => simp [slot] at atIndex
    | 0::p =>
      rw [slot] at atIndex
      rw [substitute,focus]
      exact focus_binder σ a atIndex
    | 1::p =>
      rw [slot] at atIndex
      rw [substitute,focus]
      exact b σ atIndex
  | happly _ xs ih | hcollection _ xs _ ih =>
    cases p with
    | nil => simp [slot] at atIndex
    | cons j p =>
      rw [slot] at atIndex
      obtain ⟨x,atJ,inside⟩ := Option.bind_eq_some_iff.mp atIndex
      rw [substitute,focus,ContextSubstitution.substituteList_eq_map,List.getElem?_map,atJ]
      exact ih x (List.mem_of_getElem? atJ) σ inside

/-- At every emitted occurrence, the receiver uses the image of
the source argument, shifted by its new binder depth. The starting
term and the substitution may both be open. -/
theorem instantiated (h : SyntaxAction f) (t : Pattern) (σ : Assignment) (z : Leaf (f t)) :
    ∃ i n m, slot (parent h t z).val t = some i ∧
      focus (parent h t z).val (substitute σ t) = some (n,liftBVars 0 n (σ i)) ∧
      focus z.val (f (substitute σ t)) = some (m,liftBVars 0 m (f (σ i))) := by
  obtain ⟨i,left,right⟩ := lives h ((read_iff h).mp (at_parent h t z))
  obtain ⟨n,a⟩ := focus_substitute σ left
  obtain ⟨m,b⟩ := focus_substitute (f ∘ σ) right
  exact ⟨i,n,m,left,a,by rw [h.substituteAt]; exact b⟩

#print axioms instantiated

/-- The extra parameters change no declarations of the alphabet. -/
theorem admits {sig : Alphabet} {t : Pattern} (present : Alphabet.admits sig t) (c : Mark) :
    Alphabet.admits sig (mark c t) := by
  induction t using Pattern.inductionOn generalizing c with
  | hbvar | hfvar => simp [mark,Alphabet.admits]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rw [mark]; exact ih present _
  | hsubst _ _ a b =>
    rw [mark,Alphabet.admits,Bool.and_eq_true]
    exact ⟨a (Bool.and_eq_true_iff.mp present).1 _,b (Bool.and_eq_true_iff.mp present).2 _⟩
  | happly op xs ih =>
    rw [Alphabet.admits,Bool.and_eq_true,Alphabet.fields_iff] at present
    rw [mark,Alphabet.admits,Bool.and_eq_true,List.length_mapIdx,List.length_attach,Alphabet.fields_iff]
    refine ⟨present.1,fun v hv => ?_⟩
    obtain ⟨i,h,rfl⟩ := List.mem_mapIdx.mp hv
    exact ih _ (xs.attach[i].property) (present.2 _ xs.attach[i].property) _
  | hcollection k xs r ih =>
    rw [Alphabet.admits,Alphabet.fields_iff] at present
    rw [mark,Alphabet.admits,Alphabet.fields_iff]
    intro v hv
    obtain ⟨i,h,rfl⟩ := List.mem_mapIdx.mp hv
    exact ih _ (xs.attach[i].property) (present _ xs.attach[i].property) _

/-- The finite table supplied by the compiler suffices at every
address. In particular no new constructor is needed for tags. -/
theorem using_table {sig : Alphabet} {t : Pattern} (h : SyntaxAction f)
    (present : Alphabet.admits sig t) (p : Address) :
    read (term (h.images sig)) t p = read f t p := by
  unfold read
  rw [h.realize (show Alphabet.admits sig (separate t) from admits present _)]

#print axioms using_table

/-- Number a receiving leaf in the same child order as the template.
The map on these ordinals is contravariant. -/
abbrev Positions (t : Pattern) := Fin (live t).length

def pull (h : SyntaxAction f) (t : Pattern) (i : Positions (f t)) : Positions t :=
  (index t).symm (parent h t (index _ i))

theorem pull_id (t : Pattern) (i : Positions t) :
    pull SyntaxAction.identity t i = i := by
  unfold pull
  rw [parent_identity]
  exact (index t).symm_apply_apply _

theorem pull_comp (h : SyntaxAction f) (k : SyntaxAction g) (t : Pattern) (z : Positions (g (f t))) :
    pull (h.comp k) t z = pull h t (pull k (f t) z) := by
  unfold pull
  rw [parent_comp h k,Equiv.apply_symm_apply]
  rfl

theorem selected (h : SyntaxAction f) (t : Pattern) (σ : Assignment) (z : Positions (f t)) :
    ∃ i n m, slot ((index t) (pull h t z)).val t = some i ∧
      focus ((index t) (pull h t z)).val (substitute σ t) = some (n,liftBVars 0 n (σ i)) ∧
      focus (index (f t) z).val (f (substitute σ t)) = some (m,liftBVars 0 m (f (σ i))) := by
  rw [pull,Equiv.apply_symm_apply]
  exact instantiated h t σ _

#print axioms selected
#print axioms pull_comp

namespace Examples

def takeBoth : Action := [⟨"A",2,
    .apply "B" [.multiLambda 2 ["l","r"] (.bvar 3),.lambda (some "z") (.bvar 1),.bvar 0],
    by decide +kernel⟩]

def dropFirst : Action := [⟨"B",3,
    .collection .hashBag [.bvar 2,.bvar 1,.bvar 2] none,by decide +kernel⟩]

def shared : Pattern := .apply "A" [.bvar 0,.bvar 0]

def layout (f : Action) (t : Pattern) :=
  (live (term f t)).map (read (term f) t)

/- Both source occurrences refer to slot zero. Their addresses are
distinct even under new binders, copying and subsequent deletion. -/
#guard layout takeBoth shared == [some [1],some [0],some [0]]
#guard layout dropFirst (term takeBoth shared) == [some [2],some [1,0],some [2]]
#guard layout (compose takeBoth dropFirst) shared == [some [0],some [0],some [0]]
#guard read (term takeBoth) shared [0] == none
#guard live (.subst (.bvar 0) (.bvar 0)) == [[1]]

end Examples

end Mettapedia.GSLT.Control.SyntaxAction.Occurrences
