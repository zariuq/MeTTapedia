module

public import Mettapedia.Machines.Cursor.ListCells
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

/-!
# An exact summary of the list cells a binding store holds

On the PeTTa lane a value may hold list cells (`ListCells`): the partial list `[h | t]`
is the cell `(tag h t)`.  Structural matching reads a cell as a three-element
expression, so it agrees with unification of the readings only on tag-free terms
(`ListCells.subst_eq_iff_unifies`).  Before unifying two values structurally, a matcher
must know that no cell is reachable from them through the store: among their subterms,
or in the values of the variables it meets on the way (`Reach`, `ReachesCell`).

**The summary.**  Each stored value carries a cached flag that is set whenever the value
may hold a cell, and is clear only for a tag-free term (`CarrierFlag`); a value whose
structural facts are unknown has its flag set.  A store holds flat entries and a frame
index of slots.  It counts the values whose flag is set, among the entries and in each
frame, and the frame index keeps the sum of the frame counts.  `CarrierInv` says that
every count is exact.

**Absence.**  When the counts are exact and zero and neither endpoint's flag is set:
* no list cell is reachable from either endpoint, whether or not the store has cycles
  (`values_reach_cell_false_of_summaryZero`);
* in an acyclic store every variable resolves to a tag-free term
  (`resolve_tagFree_of_summaryZero`), hence so do both endpoints;
* structural unification of the resolved endpoints is exact
  (`structural_unify_exact_of_summaryZero`): a tag-free substitution unifies them
  structurally exactly when its reading unifies their readings, and a structural unifier
  exists exactly when a unifier of the readings does (`unifiable_iff_of_tagFree`).

A store is *acyclic* when the relation "`y` occurs in the value bound to `x`" is
well-founded, so that every chain of dereferences ends (`Acyclic`).  With finitely many
bindings this is the absence of a variable that reaches itself (`acyclic_iff_no_cycle`).
Resolution (`resolve`) replaces each bound variable by its value, recursively; it exists
only in an acyclic store.

**Exact counts.**  Every operation adjusts the counts by the change it makes and keeps
`CarrierInv`: appending, overwriting and removing a flat entry; the counted slot write,
the one write through which a slot changes value (`FrameIndex.write`); registering,
recycling and rearranging frames; replacing a frame's slots together with their count.
Arena promotion is an overwrite after which the flag can only be clearer.

**Checkpoints.**  A checkpoint keeps, of the flat entries, only their number and one bit,
set when their count was nonzero (`Mark`).  Rolling back cuts the entries and restores
their count from the bit: zero when clear, a recount when set (`Store.restoreEntries`).
The bit stays truthful under appends, slot writes and promotion (`MarkValid`), and
compaction remaps every checkpoint with a recomputed bit (`markValid_compact`).  Frame
changes are logged with records that undo them through the same counted operations, so
replaying any log keeps the counts exact (`IndexInv.undoAll`), and after any history of
logged operations rollback gives back the store at the checkpoint, every count included
(`Builder.rollback_restores`).

**Controls.**  A cell bound behind a variable, inside a compound, or three dereferences
away in a frame slot makes the count nonzero, and structural matching of the resolved
endpoint would there turn a success of the reference into a failure (N1–N3).  Rollback
takes the counts `0 → 1 → 0`, `1 → 2 → 1` and `1 → 0 → 1` exactly (N4).  Compaction with
a stale checkpoint breaks the summary; with remapped checkpoints it does not (N5).
Promotion moves an unvalidated value's count from one to zero, while a flag set below a
clear checkpoint makes it untruthful (N6).  Counts that a write bypassed read zero while
a cell is reachable, so the invariant, not the count, licenses the skip; and `$0 = (f $0)`
has a zero summary but no resolution, so acyclicity is a premise of its own.

In CeTTa the walk is `petta_machine_values_reach_cell`, the counted slot write is
`bindings_frame_index_replace_slot_value`, and the bit is one of the `derived_nonzero`
bits of a builder checkpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ListCarrierSummary

open ListCells ListCells.Tm

/-! ## Tags, occurrences and substitution -/

mutual
/-- Whether the carrier tag occurs anywhere in a term. -/
def hasTag : Tm → Bool
  | .sym _ => false
  | .var _ => false
  | .tag => true
  | .expr xs => hasTagList xs
/-- Whether the carrier tag occurs in some element. -/
def hasTagList : List Tm → Bool
  | [] => false
  | x :: xs => hasTag x || hasTagList xs
end

theorem hasTagList_eq_false {xs : List Tm} :
    hasTagList xs = false ↔ ∀ x ∈ xs, hasTag x = false := by
  induction xs with
  | nil => simp [hasTagList]
  | cons x xs ih => simp [hasTagList, ih]

theorem tagFree_expr_iff {xs : List Tm} : TagFree (.expr xs) ↔ ∀ x ∈ xs, TagFree x :=
  ⟨fun h => by cases h with | expr _ h => exact h, fun h => .expr xs h⟩

/-- The tag test decides tag-freeness. -/
theorem hasTag_eq_false_iff (t : Tm) : hasTag t = false ↔ TagFree t := by
  induction t using Tm.induction with
  | sym s => exact ⟨fun _ => .sym s, fun _ => rfl⟩
  | var v => exact ⟨fun _ => .var v, fun _ => rfl⟩
  | tag => exact ⟨fun h => by simp [hasTag] at h, fun h => by cases h⟩
  | expr xs ih =>
    rw [show hasTag (.expr xs) = hasTagList xs from rfl, hasTagList_eq_false, tagFree_expr_iff]
    exact forall₂_congr fun x hx => ih x hx

theorem occurs_var_self (v : ℕ) : (Tm.var v).occurs v = true := by
  simp [occurs]

theorem occurs_expr_of_mem {xs : List Tm} {x : Tm} {y : ℕ} (hx : x ∈ xs)
    (hy : x.occurs y = true) : (Tm.expr xs).occurs y = true := by
  change occursList y xs = true
  cases h : occursList y xs with
  | true => rfl
  | false =>
    rw [occursList_eq_false.mp h x hx] at hy
    cases hy

/-- Substitution reads only the variables that occur. -/
theorem subst_congr {σ τ : ℕ → Tm} (t : Tm) (h : ∀ y, t.occurs y = true → σ y = τ y) :
    t.subst σ = t.subst τ := by
  induction t using Tm.induction with
  | sym => rfl
  | var v => exact h v (occurs_var_self v)
  | tag => rfl
  | expr xs ih =>
    rw [subst_expr, subst_expr]
    exact congrArg Tm.expr (List.map_congr_left fun x hx =>
      ih x hx fun y hy => h y (occurs_expr_of_mem hx hy))

/-- Substitution keeps a term tag-free when the images of its occurring variables are. -/
theorem tagFree_subst_of_occurs {a : Tm} {σ : ℕ → Tm} (ha : TagFree a)
    (hσ : ∀ v, a.occurs v = true → TagFree (σ v)) : TagFree (a.subst σ) := by
  induction ha with
  | sym s => exact .sym s
  | var v => exact hσ v (occurs_var_self v)
  | expr xs _ ih =>
    rw [subst_expr]
    refine .expr _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ih x hx fun v hv => hσ v (occurs_expr_of_mem hx hv)

/-! ## Structural and list-aware unification agree on tag-free terms

`ListCells.subst_eq_iff_unifies` equates, for a tag-free substitution, structural
equality of two tag-free instances with unification of their readings.  The
two questions "is there a structural unifier" and "is there a unifier of the
readings" then also coincide: a structural unifier loses nothing when its tags
are erased (`erase`), and a unifier of the readings is met structurally by
embedding its images as tag-free terms (`embed`). -/

mutual
/-- The term with every carrier tag replaced by the symbol `0`. -/
def erase : Tm → Tm
  | .sym s => .sym s
  | .var v => .var v
  | .tag => .sym 0
  | .expr xs => .expr (eraseList xs)
/-- The elements, erased. -/
def eraseList : List Tm → List Tm
  | [] => []
  | x :: xs => erase x :: eraseList xs
end

theorem eraseList_eq_map (xs : List Tm) : eraseList xs = xs.map erase := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [eraseList, ih]; rfl

theorem erase_expr (xs : List Tm) : erase (.expr xs) = .expr (xs.map erase) := by
  rw [← eraseList_eq_map]; rfl

theorem erase_tagFree (t : Tm) : TagFree (erase t) := by
  induction t using Tm.induction with
  | sym s => exact .sym s
  | var v => exact .var v
  | tag => exact .sym 0
  | expr xs ih =>
    rw [erase_expr]
    refine .expr _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ih x hx

theorem erase_of_tagFree {t : Tm} (ht : TagFree t) : erase t = t := by
  induction ht with
  | sym => rfl
  | var => rfl
  | expr xs _ ih =>
    rw [erase_expr]
    exact congrArg Tm.expr ((List.map_congr_left ih).trans (List.map_id' xs))

/-- Erasing commutes with substitution. -/
theorem erase_subst (σ : ℕ → Tm) (t : Tm) :
    erase (t.subst σ) = (erase t).subst fun v => erase (σ v) := by
  induction t using Tm.induction with
  | sym => rfl
  | var => rfl
  | tag => rfl
  | expr xs ih =>
    rw [subst_expr, erase_expr, erase_expr, subst_expr, List.map_map, List.map_map]
    exact congrArg Tm.expr (List.map_congr_left ih)

/-- A reading as a tag-free term: a proper list becomes the flat expression of its
elements; an improper tail is kept as the last element of a three-element expression. -/
def embed : PT → Tm
  | .atom s => .sym s
  | .var v => .var v
  | .nil => .expr []
  | .cons h t =>
    match embed t with
    | .expr ys => .expr (embed h :: ys)
    | u => .expr [.sym 0, embed h, u]

theorem embed_cons_of_expr {h t : PT} {ys : List Tm} (e : embed t = .expr ys) :
    embed (.cons h t) = .expr (embed h :: ys) := by
  simp only [embed, e]

theorem embed_cons_of_not_expr {h t : PT} (ne : ∀ ys, embed t ≠ .expr ys) :
    embed (.cons h t) = .expr [.sym 0, embed h, embed t] := by
  cases e : embed t with
  | expr ys => exact absurd e (ne ys)
  | sym s => simp only [embed, e]
  | var v => simp only [embed, e]
  | tag => simp only [embed, e]

theorem embed_tagFree (p : PT) : TagFree (embed p) := by
  induction p with
  | atom s => exact .sym s
  | var v => exact .var v
  | nil => exact .expr [] fun _ h => nomatch h
  | cons h t ihh iht =>
    by_cases he : ∃ ys, embed t = .expr ys
    · obtain ⟨ys, e⟩ := he
      rw [embed_cons_of_expr e]
      rw [e] at iht
      exact .expr _ fun x hx => (List.mem_cons.mp hx).elim (fun hx => hx ▸ ihh)
        (tagFree_expr_iff.mp iht x)
    · rw [embed_cons_of_not_expr fun ys e => he ⟨ys, e⟩]
      refine .expr _ fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [.sym 0, ihh, iht]

/-- Embedding the images of a substitution meets a tag-free term exactly as the
substitution meets its reading. -/
theorem embed_subst_of_denote (θ : ℕ → PT) {a : Tm} (ha : TagFree a) :
    ∀ {p : PT}, a.denote = some p → embed (p.subst θ) = a.subst fun v => embed (θ v) := by
  induction ha with
  | sym s =>
    intro p hp
    cases (Option.some.inj hp : PT.atom s = p)
    rfl
  | var v =>
    intro p hp
    cases (Option.some.inj hp : PT.var v = p)
    rfl
  | expr xs hxs ih =>
    intro p hp
    rw [(TagFree.expr xs hxs).denote_expr] at hp
    rw [subst_expr]
    clear hxs
    induction xs generalizing p with
    | nil =>
      cases (Option.some.inj hp : PT.nil = p)
      rfl
    | cons x xs ihx =>
      rw [denoteList_cons] at hp
      obtain ⟨px, pxs, hx, hxs, rfl⟩ := PT.map₂_cons_eq_some hp
      have tail := ihx (fun y hy => ih y (List.mem_cons_of_mem x hy)) hxs
      show embed (.cons (px.subst θ) (pxs.subst θ)) = _
      rw [embed_cons_of_expr tail, ih x (List.mem_cons_self ..) hx, List.map_cons]

/-- On tag-free terms a structural unifier exists exactly when the readings unify. -/
theorem unifiable_iff_of_tagFree {a b : Tm} (ha : TagFree a) (hb : TagFree b) :
    (∃ σ : ℕ → Tm, a.subst σ = b.subst σ) ↔ ∃ θ : ℕ → PT, Unifies θ a b := by
  constructor
  · rintro ⟨σ, e⟩
    have hσ : ∀ v, TagFree (erase (σ v)) := fun v => erase_tagFree _
    have e' : (a.subst fun v => erase (σ v)) = b.subst fun v => erase (σ v) := by
      have := congrArg erase e
      rwa [erase_subst, erase_subst, erase_of_tagFree ha, erase_of_tagFree hb] at this
    choose θ hθ using fun v => (hσ v).wellFormed
    exact ⟨θ, (subst_eq_iff_unifies ha hb hσ hθ).mp e'⟩
  · rintro ⟨θ, p, q, hp, hq, e⟩
    exact ⟨fun v => embed (θ v), by
      rw [← embed_subst_of_denote θ ha hp, ← embed_subst_of_denote θ hb hq, e]⟩

/-! ## Resolution through a store

A store is seen here through its lookup: `look x` is the term the variable `x`
is bound to, if any.  The term a variable stands for is found by replacing,
recursively, each bound variable by its value. -/

/-- `y` occurs in the term `x` is bound to. -/
def Dep (look : ℕ → Option Tm) (y x : ℕ) : Prop :=
  ∃ t, look x = some t ∧ t.occurs y = true

/-- **Acyclicity.** There is no infinite chain `x₀, x₁, …` of variables in which each
`xᵢ₊₁` occurs in the value bound to `xᵢ`: dereferencing through the store always
ends.  With finitely many bindings this is the absence of a variable that reaches
itself (`acyclic_iff_no_cycle`). -/
abbrev Acyclic (look : ℕ → Option Tm) : Prop := WellFounded (Dep look)

/-- Every bound value is tag-free. -/
def BoundTagFree (look : ℕ → Option Tm) : Prop := ∀ x t, look x = some t → TagFree t

/-- The term a variable stands for in an acyclic store: itself when unbound, otherwise
its value with every variable resolved. -/
noncomputable def resolve (look : ℕ → Option Tm) (h : Acyclic look) : ℕ → Tm :=
  h.fix fun x rec =>
    match hx : look x with
    | none => .var x
    | some t => t.subst fun y => if hy : t.occurs y = true then rec y ⟨t, hx, hy⟩ else .var y

theorem resolve_of_none {look : ℕ → Option Tm} (h : Acyclic look) {x : ℕ}
    (hx : look x = none) : resolve look h x = .var x := by
  rw [resolve, WellFounded.fix_eq]
  split
  · rfl
  · next t ht => rw [hx] at ht; cases ht

theorem resolve_of_some {look : ℕ → Option Tm} (h : Acyclic look) {x : ℕ} {t : Tm}
    (hx : look x = some t) : resolve look h x = t.subst (resolve look h) := by
  rw [resolve, WellFounded.fix_eq]
  split
  · next hn => rw [hx] at hn; cases hn
  · next t' ht =>
    rw [hx] at ht
    cases ht
    exact subst_congr t fun y hy => dite_eq_left hy

/-- Resolution is tag-free when every bound value is. -/
theorem resolve_tagFree {look : ℕ → Option Tm} (hb : BoundTagFree look) (h : Acyclic look)
    (x : ℕ) : TagFree (resolve look h x) := by
  refine h.induction (C := fun x => TagFree (resolve look h x)) x fun x ih => ?_
  cases hx : look x with
  | none => rw [resolve_of_none h hx]; exact .var x
  | some t =>
    rw [resolve_of_some h hx]
    exact tagFree_subst_of_occurs (hb x t hx) fun y hy => ih y ⟨t, hx, hy⟩

/-- A store is acyclic when some rank decreases from each bound variable to every
variable of its value. -/
theorem acyclic_of_rank {look : ℕ → Option Tm} (rank : ℕ → ℕ)
    (h : ∀ x t y, look x = some t → t.occurs y = true → rank y < rank x) : Acyclic look :=
  Subrelation.wf (fun {y x} ⟨t, hx, hy⟩ => h x t y hx hy) (InvImage.wf rank Nat.lt_wfRel.wf)

theorem acc_irrefl {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun hx => ih x hx hx

/-- With finitely many bound variables, acyclicity is the absence of a variable that
reaches itself through bound values. -/
theorem acyclic_iff_no_cycle {look : ℕ → Option Tm} (bound : List ℕ)
    (hbound : ∀ x t, look x = some t → x ∈ bound) :
    Acyclic look ↔ ∀ x, ¬ Relation.TransGen (Dep look) x x := by
  constructor
  · intro h x hx
    exact acc_irrefl (h.transGen.apply x) hx
  · intro h
    have target : ∀ {y x}, Dep look y x → x ∈ bound.toFinset := fun ⟨t, hx, _⟩ =>
      List.mem_toFinset.mpr (hbound _ t hx)
    let r : bound.toFinset → bound.toFinset → Prop := fun a b =>
      Relation.TransGen (Dep look) a.1 b.1
    have : IsTrans bound.toFinset r := ⟨fun _ _ _ hab hbc => hab.trans hbc⟩
    have : Std.Irrefl r := ⟨fun a ha => h a.1 ha⟩
    have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
    have free : ∀ y, y ∉ bound.toFinset → Acc (Dep look) y := fun y hy =>
      Acc.intro y fun _ hz => absurd (target hz) hy
    have inside : ∀ a : bound.toFinset, Acc (Dep look) a.1 := fun a =>
      wf.induction (C := fun a : bound.toFinset => Acc (Dep look) a.1) a fun a ih =>
        Acc.intro a.1 fun y hy =>
          if hy' : y ∈ bound.toFinset then ih ⟨y, hy'⟩ (.single hy) else free y hy'
    exact ⟨fun x => if hx : x ∈ bound.toFinset then inside ⟨x, hx⟩ else free x hx⟩

/-! ## Reaching a list cell -/

/-- `s` is reachable from `t`: a subterm of `t`, or reachable from the value bound to a
variable reachable from `t`.  These are the terms a walk visits that dereferences bound
variables. -/
inductive Reach (look : ℕ → Option Tm) : Tm → Tm → Prop
  | refl (t : Tm) : Reach look t t
  | elem {xs : List Tm} {x s : Tm} : x ∈ xs → Reach look x s → Reach look (.expr xs) s
  | bound {x : ℕ} {t s : Tm} : look x = some t → Reach look t s → Reach look (.var x) s

/-- A list cell is reachable from `t`. -/
def ReachesCell (look : ℕ → Option Tm) (t : Tm) : Prop := ∃ s, Reach look t s ∧ IsCell s

/-- From a tag-free term, through tag-free bound values, only tag-free terms are
reachable. -/
theorem Reach.tagFree {look : ℕ → Option Tm} (hb : BoundTagFree look) {t s : Tm}
    (r : Reach look t s) (ht : TagFree t) : TagFree s := by
  induction r with
  | refl => exact ht
  | elem hx _ ih => exact ih (tagFree_expr_iff.mp ht _ hx)
  | bound hx _ ih => exact ih (hb _ _ hx)

theorem not_reachesCell {look : ℕ → Option Tm} (hb : BoundTagFree look) {t : Tm}
    (ht : TagFree t) : ¬ ReachesCell look t :=
  fun ⟨_, r, hc⟩ => (r.tagFree hb ht).not_isCell hc

/-! ## List arithmetic -/

theorem sum_map_set_add {α : Type} (f : α → ℕ) {l : List α} {i : ℕ} {b : α} (a : α)
    (h : l[i]? = some b) : ((l.set i a).map f).sum + f b = (l.map f).sum + f a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem sum_map_eraseIdx_add {α : Type} (f : α → ℕ) {l : List α} {i : ℕ} {b : α}
    (h : l[i]? = some b) : ((l.eraseIdx i).map f).sum + f b = (l.map f).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.eraseIdx_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem sum_map_perm {α : Type} (f : α → ℕ) {l l' : List α} (h : l.Perm l') :
    (l.map f).sum = (l'.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_map_eq_zero {α : Type} {f : α → ℕ} {l : List α} (h : (l.map f).sum = 0) {a : α}
    (ha : a ∈ l) : f a = 0 :=
  List.sum_eq_zero_iff_forall_eq_nat.mp h _ (List.mem_map_of_mem ha)

/-! ## Binding stores -/

section Layout

variable {V : Type}

/-- A frame of slots: the variables of one activation, each slot unbound (`none`) or
holding a value, with the number of its values whose flag is set. -/
structure Frame (V : Type) where
  epoch : ℕ
  slots : List (Option V)
  count : ℕ

/-- The frames of a store, with the sum of their counts. -/
structure FrameIndex (V : Type) where
  frames : List (Frame V)
  total : ℕ

/-- A binding store: flat entries `(variable, value)`, newest last, with the number of
entry values whose flag is set; and a frame index. -/
structure Store (V : Type) where
  entries : List (ℕ × V)
  entryCount : ℕ
  index : FrameIndex V

/-- The value of the newest flat entry for `x`. -/
def newest (es : List (ℕ × V)) (x : ℕ) : Option V :=
  (es.reverse.find? fun e => e.1 == x).map Prod.snd

/-- Slot `s` of the frame at epoch `e`, when the index holds that frame and slot. -/
def FrameIndex.slot? (I : FrameIndex V) (e s : ℕ) : Option (Option V) :=
  (I.frames.find? fun f => f.epoch == e).bind fun f => f.slots[s]?

/-- The value of `x`.  `coord x = some (e, s)` places `x` at slot `s` of the frame at
epoch `e`: a frame holding that slot is the authority for `x`, bound or unbound.  Every
other variable reads its newest flat entry. -/
def Store.lookup (coord : ℕ → Option (ℕ × ℕ)) (E : Store V) (x : ℕ) : Option V :=
  match (coord x).bind fun c => E.index.slot? c.1 c.2 with
  | some o => o
  | none => newest E.entries x

/-- `v` is held by the store, as an entry's value or in a slot. -/
def Stored (E : Store V) (v : V) : Prop :=
  (∃ x, (x, v) ∈ E.entries) ∨ ∃ f ∈ E.index.frames, some v ∈ f.slots

/-- The summary reports no value that may carry a list. -/
def SummaryZero (E : Store V) : Prop := E.entryCount = 0 ∧ E.index.total = 0

instance (E : Store V) : Decidable (SummaryZero E) := inferInstanceAs (Decidable (_ ∧ _))

/-! ### Operations on whole frames -/

namespace FrameIndex

/-- The index with no frames. -/
def empty : FrameIndex V := ⟨[], 0⟩

/-- Register a frame at `epoch` with `n` unbound slots. -/
def register (I : FrameIndex V) (epoch n : ℕ) : FrameIndex V :=
  ⟨I.frames ++ [⟨epoch, List.replicate n none, 0⟩], I.total⟩

/-- Remove the frame at position `i`, subtracting its count from the total. -/
def recycle (I : FrameIndex V) (i : ℕ) : FrameIndex V :=
  match I.frames[i]? with
  | none => I
  | some f => ⟨I.frames.eraseIdx i, I.total - f.count⟩

/-- Replace the slots and the count of the frame at position `i`, adjusting the total. -/
def replace (I : FrameIndex V) (i : ℕ) (slots : List (Option V)) (count : ℕ) :
    FrameIndex V :=
  match I.frames[i]? with
  | none => I
  | some f => ⟨I.frames.set i { f with slots := slots, count := count }, I.total - f.count + count⟩

/-- Rearrange the slots of the frame at position `i`, keeping its count. -/
def reslot (I : FrameIndex V) (i : ℕ) (slots : List (Option V)) : FrameIndex V :=
  match I.frames[i]? with
  | none => I
  | some f => ⟨I.frames.set i { f with slots := slots }, I.total⟩

end FrameIndex

namespace Store

/-- The store with no bindings. -/
def empty : Store V := ⟨[], 0, FrameIndex.empty⟩

/-- Register a frame at `epoch` with `n` unbound slots. -/
def registerFrame (E : Store V) (epoch n : ℕ) : Store V :=
  { E with index := E.index.register epoch n }

/-- Remove the frame at position `i`. -/
def recycleFrame (E : Store V) (i : ℕ) : Store V := { E with index := E.index.recycle i }

/-- Replace the slots of the frame at position `i`, with a count for them. -/
def replacePayload (E : Store V) (i : ℕ) (slots : List (Option V)) (count : ℕ) : Store V :=
  { E with index := E.index.replace i slots count }

/-- Rearrange the slots of the frame at position `i`. -/
def reslot (E : Store V) (i : ℕ) (slots : List (Option V)) : Store V :=
  { E with index := E.index.reslot i slots }

end Store

theorem summaryZero_empty : SummaryZero (Store.empty : Store V) := ⟨rfl, rfl⟩

/-! ### Checkpoints of the flat entries -/

/-- What a checkpoint keeps of the flat entries: their number, and one bit, set when the
count of entry values whose flag is set was nonzero. -/
structure Mark where
  len : ℕ
  nonzero : Bool

/-- The checkpoint of the current flat entries. -/
def Store.mark (E : Store V) : Mark := ⟨E.entries.length, E.entryCount != 0⟩

/-- The entries whose mark is set, in order: what a compaction keeps. -/
def select {α : Type} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: select bs xs else select bs xs
  | _, _ => []

/-- Selecting from a prefix selects a prefix. -/
theorem select_take_prefix {α : Type} :
    ∀ (bs : List Bool) (xs : List α) (k : ℕ), select (bs.take k) (xs.take k) <+: select bs xs
  | [], _, _ => by simp [select]
  | _ :: _, [], _ => by simp [select]
  | _ :: _, _ :: _, 0 => by simp [select]
  | b :: bs, x :: xs, k + 1 => by
    have ih := select_take_prefix bs xs k
    cases b
    · simpa [select] using ih
    · simpa [select, List.prefix_cons_inj] using ih

theorem lookup_stored {coord : ℕ → Option (ℕ × ℕ)} {E : Store V} {x : ℕ} {v : V}
    (h : E.lookup coord x = some v) : Stored E v := by
  unfold Store.lookup at h
  split at h
  · next o ho =>
    subst h
    right
    obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨f, hf, hs⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨f, List.mem_of_find?_eq_some hf, List.mem_of_getElem? hs⟩
  · left
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨e.1, List.mem_reverse.mp (List.mem_of_find?_eq_some he)⟩

end Layout

/-! ## Flagged values and the summary -/

/-- A stored value means a term, and carries a cached flag that is set whenever the value
may hold a list cell: a clear flag promises that its term is tag-free.  A flag may be set
needlessly, for a value whose structural facts are not known. -/
class CarrierFlag (V : Type) where
  term : V → Tm
  mayCarry : V → Bool
  mayCarry_sound : ∀ v, mayCarry v = false → TagFree (term v)

open CarrierFlag

variable {V : Type} [CarrierFlag V]

/-- One for a value whose flag is set. -/
def weight (v : V) : ℕ := if mayCarry v then 1 else 0

/-- One for a slot holding a value whose flag is set. -/
def slotWeight (o : Option V) : ℕ := if o.any mayCarry then 1 else 0

/-- The number of flat entries whose value has its flag set. -/
def entryCarriers (es : List (ℕ × V)) : ℕ := (es.map fun e => weight e.2).sum

/-- The number of slots holding a value whose flag is set. -/
def slotCarriers (ss : List (Option V)) : ℕ := (ss.map slotWeight).sum

theorem weight_eq_zero {v : V} : weight v = 0 ↔ mayCarry v = false := by
  unfold weight; cases mayCarry v <;> simp

theorem slotWeight_some (v : V) : slotWeight (some v) = weight v := rfl

theorem slotWeight_none : slotWeight (none : Option V) = 0 := rfl

/-- The store as resolution sees it: the term each variable is bound to. -/
def Store.view (coord : ℕ → Option (ℕ × ℕ)) (E : Store V) (x : ℕ) : Option Tm :=
  (E.lookup coord x).map term

/-- The counts of a frame index are exact. -/
structure IndexInv (I : FrameIndex V) : Prop where
  frames : ∀ f ∈ I.frames, f.count = slotCarriers f.slots
  total : I.total = (I.frames.map Frame.count).sum

/-- **The summary invariant.** Each count is the number of values, in its part of the
store, whose flag is set. -/
structure CarrierInv (E : Store V) : Prop where
  entries : E.entryCount = entryCarriers E.entries
  index : IndexInv E.index

/-- When the summary is zero, no stored value has its flag set. -/
theorem mayCarry_eq_false_of_summaryZero {E : Store V} (hInv : CarrierInv E)
    (hZero : SummaryZero E) {v : V} (hv : Stored E v) : mayCarry v = false := by
  rcases hv with ⟨x, hx⟩ | ⟨f, hf, hs⟩
  · have h0 : entryCarriers E.entries = 0 := by rw [← hInv.entries]; exact hZero.1
    exact weight_eq_zero.mp (sum_map_eq_zero h0 hx)
  · have hsum : (E.index.frames.map Frame.count).sum = 0 := by
      rw [← hInv.index.total]; exact hZero.2
    have hs0 : slotCarriers f.slots = 0 := by
      rw [← hInv.index.frames f hf]; exact sum_map_eq_zero hsum hf
    exact weight_eq_zero.mp (sum_map_eq_zero hs0 hs)

/-- When the summary is zero, every bound value is tag-free. -/
theorem boundTagFree_view {E : Store V} (hInv : CarrierInv E) (hZero : SummaryZero E)
    (coord : ℕ → Option (ℕ × ℕ)) : BoundTagFree (E.view coord) := by
  intro x t hx
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact mayCarry_sound v (mayCarry_eq_false_of_summaryZero hInv hZero (lookup_stored hv))

/-! ## Carrier absence -/

section Absence

variable {E : Store V} {coord : ℕ → Option (ℕ × ℕ)}

/-- **Resolution is tag-free.** In an acyclic store whose summary is zero, every
variable resolves to a tag-free term. -/
theorem resolve_tagFree_of_summaryZero (hInv : CarrierInv E) (hZero : SummaryZero E)
    (hAcyc : Acyclic (E.view coord)) (x : ℕ) : TagFree (resolve (E.view coord) hAcyc x) :=
  resolve_tagFree (boundTagFree_view hInv hZero coord) hAcyc x

/-- **No cell is reachable.** When the summary is zero and neither endpoint's flag is set,
no list cell is reachable from either endpoint through the store.  This needs no
acyclicity: everything reachable is tag-free. -/
theorem values_reach_cell_false_of_summaryZero (hInv : CarrierInv E) (hZero : SummaryZero E)
    {left right : V} (hL : mayCarry left = false) (hR : mayCarry right = false) :
    ¬ ReachesCell (E.view coord) (term left) ∧ ¬ ReachesCell (E.view coord) (term right) :=
  ⟨not_reachesCell (boundTagFree_view hInv hZero coord) (mayCarry_sound _ hL),
    not_reachesCell (boundTagFree_view hInv hZero coord) (mayCarry_sound _ hR)⟩

/-- Both endpoints, resolved through an acyclic store whose summary is zero, are
tag-free. -/
theorem resolved_tagFree_of_summaryZero (hInv : CarrierInv E) (hZero : SummaryZero E)
    (hAcyc : Acyclic (E.view coord)) {left right : V} (hL : mayCarry left = false)
    (hR : mayCarry right = false) :
    TagFree ((term left).subst (resolve (E.view coord) hAcyc)) ∧
      TagFree ((term right).subst (resolve (E.view coord) hAcyc)) :=
  ⟨(mayCarry_sound _ hL).subst (resolve_tagFree_of_summaryZero hInv hZero hAcyc),
    (mayCarry_sound _ hR).subst (resolve_tagFree_of_summaryZero hInv hZero hAcyc)⟩

/-- **Structural unification is exact.** Resolve both endpoints through an acyclic store
whose summary is zero, neither flag being set.  For every tag-free substitution, the
resolved endpoints are structurally equal exactly when its reading unifies their
readings; and a structural unifier exists exactly when a unifier of the readings does. -/
theorem structural_unify_exact_of_summaryZero (hInv : CarrierInv E) (hZero : SummaryZero E)
    (hAcyc : Acyclic (E.view coord)) {left right : V} (hL : mayCarry left = false)
    (hR : mayCarry right = false) :
    let a := (term left).subst (resolve (E.view coord) hAcyc)
    let b := (term right).subst (resolve (E.view coord) hAcyc)
    (∀ (σ : ℕ → Tm) (θ : ℕ → PT), (∀ v, TagFree (σ v)) → Represents σ θ →
        (a.subst σ = b.subst σ ↔ Unifies θ a b)) ∧
      ((∃ σ : ℕ → Tm, a.subst σ = b.subst σ) ↔ ∃ θ : ℕ → PT, Unifies θ a b) := by
  intro a b
  obtain ⟨ha, hb⟩ := resolved_tagFree_of_summaryZero hInv hZero hAcyc hL hR
  exact ⟨fun σ θ hσ hθ => subst_eq_iff_unifies ha hb hσ hθ, unifiable_iff_of_tagFree ha hb⟩

/-- The list-aware question asked through the store is the reading question on the
endpoints themselves: the resolution represents a substitution of readings `ρ`, and a
unifier of the resolved endpoints is a unifier of the endpoints after `ρ`. -/
theorem unify_through_store (hInv : CarrierInv E) (hZero : SummaryZero E)
    (hAcyc : Acyclic (E.view coord)) (left right : V) :
    ∃ ρ : ℕ → PT, Represents (resolve (E.view coord) hAcyc) ρ ∧ ∀ θ : ℕ → PT,
      (Unifies θ ((term left).subst (resolve (E.view coord) hAcyc))
          ((term right).subst (resolve (E.view coord) hAcyc)) ↔
        Unifies (fun w => (ρ w).subst θ) (term left) (term right)) := by
  choose ρ hρ using fun x => (resolve_tagFree_of_summaryZero hInv hZero hAcyc x).wellFormed
  exact ⟨ρ, hρ, fun θ => unifies_subst hρ θ _ _⟩

end Absence

/-! ## Writes of values, and the exactness of every count -/

/-- Write slot `s` of the frame at position `i`.  Every change of a slot's value, a
restore on rollback included, goes through this write, which adjusts the frame's count
and the total by the change in the slot's weight. -/
def FrameIndex.write (I : FrameIndex V) (i s : ℕ) (o : Option V) : FrameIndex V :=
  match I.frames[i]? with
  | none => I
  | some f =>
    match f.slots[s]? with
    | none => I
    | some old =>
      ⟨I.frames.set i ⟨f.epoch, f.slots.set s o, f.count + slotWeight o - slotWeight old⟩,
        I.total + slotWeight o - slotWeight old⟩

namespace Store

/-- Write slot `s` of the frame at position `i`. -/
def writeSlot (E : Store V) (i s : ℕ) (o : Option V) : Store V :=
  { E with index := E.index.write i s o }

/-- Append a flat entry. -/
def bindEntry (E : Store V) (x : ℕ) (v : V) : Store V :=
  { E with entries := E.entries ++ [(x, v)], entryCount := E.entryCount + weight v }

/-- Overwrite the value of the entry at position `i`. -/
def overwriteEntry (E : Store V) (i : ℕ) (v : V) : Store V :=
  match E.entries[i]? with
  | none => E
  | some (x, old) =>
    { E with entries := E.entries.set i (x, v),
             entryCount := E.entryCount + weight v - weight old }

/-- Remove the entry at position `i`. -/
def removeEntry (E : Store V) (i : ℕ) : Store V :=
  match E.entries[i]? with
  | none => E
  | some (_, old) =>
    { E with entries := E.entries.eraseIdx i, entryCount := E.entryCount - weight old }

end Store

theorem slotCarriers_replicate_none (n : ℕ) :
    slotCarriers (List.replicate n (none : Option V)) = 0 := by
  simp [slotCarriers, slotWeight_none]

/-- Rearranging a frame's live values among more slots keeps its count. -/
theorem slotCarriers_of_perm {slots slots' : List (Option V)} {k : ℕ}
    (hp : slots'.Perm (slots ++ List.replicate k none)) :
    slotCarriers slots' = slotCarriers slots := by
  unfold slotCarriers
  rw [sum_map_perm slotWeight hp, List.map_append, List.sum_append]
  have := slotCarriers_replicate_none (V := V) k
  unfold slotCarriers at this
  omega

namespace IndexInv

variable {I : FrameIndex V}

theorem empty : IndexInv (FrameIndex.empty : FrameIndex V) := ⟨fun _ h => (nomatch h), rfl⟩

theorem write (hI : IndexInv I) (i s : ℕ) (o : Option V) : IndexInv (I.write i s o) := by
  unfold FrameIndex.write
  split
  · exact hI
  · next f hf =>
    split
    · exact hI
    · next old hs =>
      have hc := hI.frames f (List.mem_of_getElem? hf)
      have key := sum_map_set_add slotWeight o hs
      have hsum := sum_map_set_add Frame.count
        (⟨f.epoch, f.slots.set s o, f.count + slotWeight o - slotWeight old⟩ : Frame V) hf
      have ht := hI.total
      unfold slotCarriers at hc
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
        · exact hI.frames g hg
        · unfold slotCarriers
          simp only
          omega
      · simp only at hsum ⊢
        omega

theorem register (hI : IndexInv I) (epoch n : ℕ) : IndexInv (I.register epoch n) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact hI.frames g hg
    · rw [List.mem_singleton.mp hg]
      exact (slotCarriers_replicate_none n).symm
  · simp [FrameIndex.register, hI.total]

theorem recycle (hI : IndexInv I) (i : ℕ) : IndexInv (I.recycle i) := by
  unfold FrameIndex.recycle
  split
  · exact hI
  · next f hf =>
    refine ⟨fun g hg => hI.frames g (List.mem_of_mem_eraseIdx hg), ?_⟩
    have hsum := sum_map_eraseIdx_add Frame.count hf
    have ht := hI.total
    simp only
    omega

theorem replace (hI : IndexInv I) (i : ℕ) {slots : List (Option V)} {count : ℕ}
    (hc : count = slotCarriers slots) : IndexInv (I.replace i slots count) := by
  unfold FrameIndex.replace
  split
  · exact hI
  · next f hf =>
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · exact hI.frames g hg
      · exact hc
    · have hsum := sum_map_set_add Frame.count { f with slots := slots, count := count } hf
      have hle := sum_map_eraseIdx_add Frame.count hf
      have ht := hI.total
      simp only at hsum ⊢
      omega

theorem reslot (hI : IndexInv I) (i : ℕ) {slots : List (Option V)}
    (hs : ∀ f, I.frames[i]? = some f → slotCarriers slots = slotCarriers f.slots) :
    IndexInv (I.reslot i slots) := by
  unfold FrameIndex.reslot
  split
  · exact hI
  · next f hf =>
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases List.mem_or_eq_of_mem_set hg with hg | rfl
      · exact hI.frames g hg
      · exact (hI.frames f (List.mem_of_getElem? hf)).trans (hs f hf).symm
    · have hsum := sum_map_set_add Frame.count { f with slots := slots } hf
      have ht := hI.total
      simp only at hsum ⊢
      omega

end IndexInv

namespace CarrierInv

variable {E : Store V}

theorem empty : CarrierInv (Store.empty : Store V) := ⟨rfl, IndexInv.empty⟩

theorem bindEntry (h : CarrierInv E) (x : ℕ) (v : V) : CarrierInv (E.bindEntry x v) := by
  refine ⟨?_, h.index⟩
  have he := h.entries
  simp only [Store.bindEntry, entryCarriers, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at he ⊢
  omega

theorem overwriteEntry (h : CarrierInv E) (i : ℕ) (v : V) :
    CarrierInv (E.overwriteEntry i v) := by
  unfold Store.overwriteEntry
  split
  · exact h
  · next x old hx =>
    refine ⟨?_, h.index⟩
    have key := sum_map_set_add (fun e : ℕ × V => weight e.2) (x, v) hx
    have he := h.entries
    unfold entryCarriers at he ⊢
    simp only at key ⊢
    omega

theorem removeEntry (h : CarrierInv E) (i : ℕ) : CarrierInv (E.removeEntry i) := by
  unfold Store.removeEntry
  split
  · exact h
  · next x old hx =>
    refine ⟨?_, h.index⟩
    have key := sum_map_eraseIdx_add (fun e : ℕ × V => weight e.2) hx
    have he := h.entries
    unfold entryCarriers at he ⊢
    simp only at key ⊢
    omega

theorem writeSlot (h : CarrierInv E) (i s : ℕ) (o : Option V) :
    CarrierInv (E.writeSlot i s o) := ⟨h.entries, h.index.write i s o⟩

theorem registerFrame (h : CarrierInv E) (epoch n : ℕ) :
    CarrierInv (E.registerFrame epoch n) := ⟨h.entries, h.index.register epoch n⟩

theorem recycleFrame (h : CarrierInv E) (i : ℕ) : CarrierInv (E.recycleFrame i) :=
  ⟨h.entries, h.index.recycle i⟩

theorem replacePayload (h : CarrierInv E) (i : ℕ) {slots : List (Option V)} {count : ℕ}
    (hc : count = slotCarriers slots) : CarrierInv (E.replacePayload i slots count) :=
  ⟨h.entries, h.index.replace i hc⟩

/-- Schema growth: the frame's live values are moved one to one among more slots. -/
theorem reslot (h : CarrierInv E) {i : ℕ} {f : Frame V} (hf : E.index.frames[i]? = some f)
    {slots : List (Option V)} {k : ℕ} (hp : slots.Perm (f.slots ++ List.replicate k none)) :
    CarrierInv (E.reslot i slots) :=
  ⟨h.entries, h.index.reslot i fun g hg => by
    rw [hf] at hg; cases hg; exact slotCarriers_of_perm hp⟩

end CarrierInv

/-! ## Rolling back the flat entries

Rolling back cuts the entries to the checkpoint's number and restores their count from
the checkpoint's bit alone: zero when the bit is clear, a recount when it is set.  The
bit is truthful while no entry below the checkpoint holds a value whose flag is set
although the bit is clear (`MarkValid`).  A checkpoint is truthful when taken, appends
and slot writes keep it so, and an overwrite below it keeps it so when the new value's
flag can only be clearer: arena promotion. -/

/-- The checkpoint lies within the entries, and a clear bit still means that no entry
below it holds a value whose flag is set. -/
def MarkValid (E : Store V) (m : Mark) : Prop :=
  m.len ≤ E.entries.length ∧
    (m.nonzero = false → ∀ e ∈ E.entries.take m.len, mayCarry e.2 = false)

/-- Cut the entries to the checkpoint and restore their count from its bit. -/
def Store.restoreEntries (E : Store V) (m : Mark) : Store V :=
  { E with entries := E.entries.take m.len,
           entryCount := if m.nonzero then entryCarriers (E.entries.take m.len) else 0 }

section Marks

variable {E : Store V} {m : Mark}

theorem markValid_mark (h : CarrierInv E) : MarkValid E E.mark := by
  refine ⟨le_rfl, fun hz e he => ?_⟩
  have h0 : entryCarriers E.entries = 0 := by
    rw [← h.entries]; simpa [Store.mark] using hz
  rw [Store.mark, List.take_length] at he
  exact weight_eq_zero.mp (sum_map_eq_zero h0 he)

/-- **Rollback of the entries keeps the summary exact.** -/
theorem CarrierInv.restoreEntries (h : CarrierInv E) (hm : MarkValid E m) :
    CarrierInv (E.restoreEntries m) := by
  refine ⟨?_, h.index⟩
  show (if m.nonzero then _ else 0) = entryCarriers (E.entries.take m.len)
  cases hb : m.nonzero
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun w hw => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact weight_eq_zero.mpr (hm.2 hb e he)
  · rfl

/-- Restoring a checkpoint after appends gives back the entries and their count. -/
theorem restoreEntries_mark (h : CarrierInv E) {E' : Store V} (hp : E.entries <+: E'.entries) :
    (E'.restoreEntries E.mark).entries = E.entries ∧
      (E'.restoreEntries E.mark).entryCount = E.entryCount := by
  have ht : E'.entries.take E.entries.length = E.entries := (List.prefix_iff_eq_take.mp hp).symm
  refine ⟨ht, ?_⟩
  show (if (E.entryCount != 0) then entryCarriers (E'.entries.take E.entries.length) else 0) = _
  rw [ht, ← h.entries]
  cases hc : E.entryCount with
  | zero => rfl
  | succ n => rfl

theorem MarkValid.bindEntry (hm : MarkValid E m) (x : ℕ) (v : V) :
    MarkValid (E.bindEntry x v) m := by
  refine ⟨by have := hm.1; simp [Store.bindEntry]; omega, fun hz => ?_⟩
  simp only [Store.bindEntry]
  rw [List.take_append_of_le_length hm.1]
  exact hm.2 hz

theorem MarkValid.writeSlot (hm : MarkValid E m) (i s : ℕ) (o : Option V) :
    MarkValid (E.writeSlot i s o) m := hm

theorem MarkValid.registerFrame (hm : MarkValid E m) (epoch n : ℕ) :
    MarkValid (E.registerFrame epoch n) m := hm

theorem MarkValid.recycleFrame (hm : MarkValid E m) (i : ℕ) :
    MarkValid (E.recycleFrame i) m := hm

theorem MarkValid.replacePayload (hm : MarkValid E m) (i : ℕ) (slots : List (Option V))
    (count : ℕ) : MarkValid (E.replacePayload i slots count) m := hm

theorem MarkValid.reslot (hm : MarkValid E m) (i : ℕ) (slots : List (Option V)) :
    MarkValid (E.reslot i slots) m := hm

/-- An overwrite whose new value's flag can only be clearer than the old one's, such as
arena promotion, keeps every checkpoint truthful. -/
theorem MarkValid.overwriteEntry_refine (hm : MarkValid E m) {i x : ℕ} {old v : V}
    (hx : E.entries[i]? = some (x, old)) (hv : mayCarry v = true → mayCarry old = true) :
    MarkValid (E.overwriteEntry i v) m := by
  have hE : E.overwriteEntry i v =
      { E with entries := E.entries.set i (x, v),
               entryCount := E.entryCount + weight v - weight old } := by
    unfold Store.overwriteEntry; rw [hx]
  rw [hE]
  refine ⟨by simpa using hm.1, fun hz e he => ?_⟩
  simp only at he
  rw [List.take_set] at he
  by_cases hi : i < m.len
  · rcases List.mem_or_eq_of_mem_set he with he | rfl
    · exact hm.2 hz e he
    · show mayCarry v = false
      cases hv' : mayCarry v
      · rfl
      · have hmem : (x, old) ∈ E.entries.take m.len :=
          List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact hx)
        have := hm.2 hz _ hmem
        rw [hv hv'] at this
        cases this
  · rw [List.set_eq_of_length_le (by simp; omega)] at he
    exact hm.2 hz e he

/-- An overwrite above the checkpoint keeps it truthful. -/
theorem MarkValid.overwriteEntry_above (hm : MarkValid E m) {i : ℕ} (hi : m.len ≤ i) (v : V) :
    MarkValid (E.overwriteEntry i v) m := by
  unfold Store.overwriteEntry
  split
  · exact hm
  · next x old hx =>
    refine ⟨by simpa using hm.1, fun hz e he => ?_⟩
    simp only at he
    rw [List.take_set, List.set_eq_of_length_le (by simp; omega)] at he
    exact hm.2 hz e he

/-- Rolling back to a younger checkpoint keeps an older one truthful. -/
theorem MarkValid.restoreEntries (hm : MarkValid E m) {m' : Mark} (hle : m.len ≤ m'.len) :
    MarkValid (E.restoreEntries m') m := by
  refine ⟨by have := hm.1; simp [Store.restoreEntries]; omega, fun hz => ?_⟩
  simp only [Store.restoreEntries]
  rw [List.take_take, Nat.min_eq_left hle]
  exact hm.2 hz

end Marks

/-! ## Compaction

Compaction keeps the entries whose mark is set and counts them as it copies them.  Each
surviving checkpoint is remapped: its number becomes the number of kept entries below
it, and its bit says whether one of them holds a value whose flag is set. -/

/-- Keep the entries whose mark is set, recounting. -/
def Store.compact (E : Store V) (keep : List Bool) : Store V :=
  { E with entries := select keep E.entries, entryCount := entryCarriers (select keep E.entries) }

/-- A checkpoint of the entries `es`, remapped through a compaction of them. -/
def Mark.compact (m : Mark) (es : List (ℕ × V)) (keep : List Bool) : Mark :=
  ⟨(select (keep.take m.len) (es.take m.len)).length,
    (select (keep.take m.len) (es.take m.len)).any fun e => mayCarry e.2⟩

theorem CarrierInv.compact {E : Store V} (h : CarrierInv E) (keep : List Bool) :
    CarrierInv (E.compact keep) := ⟨rfl, h.index⟩

/-- The entries below a remapped checkpoint are the kept entries below the original one. -/
theorem compact_take (E : Store V) (keep : List Bool) (m : Mark) :
    (E.compact keep).entries.take (m.compact E.entries keep).len =
      select (keep.take m.len) (E.entries.take m.len) :=
  (List.prefix_iff_eq_take.mp (select_take_prefix keep E.entries m.len)).symm

/-- **Compaction keeps every checkpoint truthful**, whatever it keeps: the remapped bit
is set exactly when a kept entry below the checkpoint has its flag set. -/
theorem markValid_compact (E : Store V) (keep : List Bool) (m : Mark) :
    MarkValid (E.compact keep) (m.compact E.entries keep) ∧
      ((m.compact E.entries keep).nonzero = true ↔
        ∃ e ∈ (E.compact keep).entries.take (m.compact E.entries keep).len,
          mayCarry e.2 = true) := by
  rw [compact_take]
  refine ⟨⟨(select_take_prefix keep E.entries m.len).length_le, fun hz e he => ?_⟩, ?_⟩
  · rw [compact_take] at he
    have := List.any_eq_false.mp hz e he
    simpa using this
  · simp [Mark.compact]

/-! ## The frame undo log and rollback

A builder logs, for each change to the frames, the record that undoes it: the slot's
previous value, the registration of a frame, or the frame's previous slots.  Rollback
replays the records made since the checkpoint, newest first, each through an operation
that keeps the counts exact, and restores the flat entries from the checkpoint's bit. -/

/-- A record of the frame undo log. -/
inductive FrameUndo (V : Type)
  | slot (frame slot : ℕ) (previous : Option V)
  | registration (frame : ℕ)
  | schema (frame : ℕ) (previous : List (Option V))

/-- Undo one record: restore a slot through the counted write, recycle a frame, or
restore a frame's slots with their recount. -/
def FrameIndex.undo (I : FrameIndex V) : FrameUndo V → FrameIndex V
  | .slot i s o => I.write i s o
  | .registration i => I.recycle i
  | .schema i ss => I.replace i ss (slotCarriers ss)

/-- Undo records, newest first. -/
def FrameIndex.undoAll (I : FrameIndex V) (log : List (FrameUndo V)) : FrameIndex V :=
  log.foldl FrameIndex.undo I

theorem FrameIndex.undoAll_append (I : FrameIndex V) (rs rs' : List (FrameUndo V)) :
    I.undoAll (rs ++ rs') = (I.undoAll rs).undoAll rs' := by
  simp [FrameIndex.undoAll, List.foldl_append]

theorem IndexInv.undo {I : FrameIndex V} (hI : IndexInv I) :
    ∀ r : FrameUndo V, IndexInv (I.undo r)
  | .slot i s o => hI.write i s o
  | .registration i => hI.recycle i
  | .schema i ss => hI.replace i (slots := ss) rfl

/-- **Replaying any undo log keeps the frame counts exact.** -/
theorem IndexInv.undoAll {I : FrameIndex V} (hI : IndexInv I) (log : List (FrameUndo V)) :
    IndexInv (I.undoAll log) := by
  induction log generalizing I with
  | nil => exact hI
  | cons r log ih => exact ih (hI.undo r)

/-- A store with its frame undo log, newest record first. -/
structure Builder (V : Type) where
  store : Store V
  log : List (FrameUndo V)

/-- A checkpoint: the mark of the flat entries and the length of the undo log. -/
structure Checkpoint where
  mark : Mark
  logLen : ℕ

namespace Builder

def checkpoint (B : Builder V) : Checkpoint := ⟨B.store.mark, B.log.length⟩

def bindEntry (B : Builder V) (x : ℕ) (v : V) : Builder V :=
  { B with store := B.store.bindEntry x v }

def writeSlot (B : Builder V) (i s : ℕ) (o : Option V) : Builder V :=
  match (B.store.index.frames[i]?).bind fun f => f.slots[s]? with
  | none => B
  | some old => ⟨B.store.writeSlot i s o, .slot i s old :: B.log⟩

def registerFrame (B : Builder V) (epoch n : ℕ) : Builder V :=
  ⟨B.store.registerFrame epoch n, .registration B.store.index.frames.length :: B.log⟩

def reslot (B : Builder V) (i : ℕ) (slots : List (Option V)) : Builder V :=
  match B.store.index.frames[i]? with
  | none => B
  | some f => ⟨B.store.reslot i slots, .schema i f.slots :: B.log⟩

/-- Roll back to a checkpoint: undo the frame records made since it, newest first, then
restore the flat entries from its mark. -/
def rollback (B : Builder V) (c : Checkpoint) : Builder V :=
  ⟨({ B.store with index := B.store.index.undoAll (B.log.take (B.log.length - c.logLen)) }
      : Store V).restoreEntries c.mark,
    B.log.drop (B.log.length - c.logLen)⟩

/-- **Rollback keeps the summary exact**, whatever the undo log holds, provided the
checkpoint's bit is truthful. -/
theorem carrierInv_rollback {B : Builder V} {c : Checkpoint} (h : CarrierInv B.store)
    (hm : MarkValid B.store c.mark) : CarrierInv (B.rollback c).store :=
  CarrierInv.restoreEntries (E := { B.store with index := _ }) ⟨h.entries, h.index.undoAll _⟩ hm

end Builder

/-! ### Rollback restores the store exactly

Each logged operation is undone by its record: a slot write by the write of the previous
value, a registration by recycling the frame, a schema change by restoring the frame's
slots with their recount.  Popped newest first, the records made since a checkpoint undo
the frames exactly, and the checkpoint's bit restores the entry count, so rollback gives
back the store at the checkpoint, every count included. -/

section Restore

variable {I : FrameIndex V}

theorem slotWeight_le_count {f : Frame V} (hc : f.count = slotCarriers f.slots) {s : ℕ}
    {old : Option V} (hs : f.slots[s]? = some old) : slotWeight old ≤ f.count := by
  have := sum_map_eraseIdx_add slotWeight hs
  unfold slotCarriers at hc
  omega

theorem count_le_total (hI : IndexInv I) {i : ℕ} {f : Frame V} (hf : I.frames[i]? = some f) :
    f.count ≤ I.total := by
  have := sum_map_eraseIdx_add Frame.count hf
  have := hI.total
  omega

theorem set_self_of_getElem? {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

theorem write_eq {i s : ℕ} {f : Frame V} {old : Option V} (hf : I.frames[i]? = some f)
    (hs : f.slots[s]? = some old) (o : Option V) :
    I.write i s o = ⟨I.frames.set i ⟨f.epoch, f.slots.set s o,
        f.count + slotWeight o - slotWeight old⟩, I.total + slotWeight o - slotWeight old⟩ := by
  unfold FrameIndex.write
  rw [hf]
  simp only
  rw [hs]

/-- Writing a slot back to its previous value undoes the write, counts included. -/
theorem write_write_self (hI : IndexInv I) {i s : ℕ} {f : Frame V} {old : Option V}
    (hf : I.frames[i]? = some f) (hs : f.slots[s]? = some old) (o : Option V) :
    (I.write i s o).write i s old = I := by
  have hi : i < I.frames.length := (List.getElem?_eq_some_iff.mp hf).1
  have hsl : s < f.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  have hc := hI.frames f (List.mem_of_getElem? hf)
  have hw := slotWeight_le_count hc hs
  have ht := count_le_total hI hf
  rw [write_eq hf hs o]
  rw [write_eq (List.getElem?_set_self hi) (List.getElem?_set_self hsl) old]
  simp only [List.set_set, set_self_of_getElem? hs]
  have hcount : f.count + slotWeight o - slotWeight old + slotWeight old - slotWeight o = f.count := by
    omega
  have htotal : I.total + slotWeight o - slotWeight old + slotWeight old - slotWeight o = I.total := by
    omega
  rw [hcount, htotal, show (⟨f.epoch, f.slots, f.count⟩ : Frame V) = f from rfl,
    set_self_of_getElem? hf]

omit [CarrierFlag V] in
/-- Recycling the frame just registered undoes the registration. -/
theorem register_recycle (epoch n : ℕ) : (I.register epoch n).recycle I.frames.length = I := by
  unfold FrameIndex.recycle FrameIndex.register
  simp only [List.getElem?_concat_length]
  rw [List.eraseIdx_append_of_length_le (le_refl _)]
  simp

/-- Restoring a frame's previous slots, with their recount, undoes a rearrangement. -/
theorem reslot_replace (hI : IndexInv I) {i : ℕ} {f : Frame V} (hf : I.frames[i]? = some f)
    (slots : List (Option V)) :
    (I.reslot i slots).replace i f.slots (slotCarriers f.slots) = I := by
  have hi : i < I.frames.length := (List.getElem?_eq_some_iff.mp hf).1
  have hc := hI.frames f (List.mem_of_getElem? hf)
  have ht := count_le_total hI hf
  unfold FrameIndex.reslot
  rw [hf]
  simp only
  unfold FrameIndex.replace
  rw [List.getElem?_set_self hi]
  simp only [List.set_set, ← hc]
  rw [show (⟨f.epoch, f.slots, f.count⟩ : Frame V) = f from rfl, set_self_of_getElem? hf,
    Nat.sub_add_cancel ht]

end Restore

omit [CarrierFlag V] in
theorem Store.ext' {E E' : Store V} (h₁ : E.entries = E'.entries)
    (h₂ : E.entryCount = E'.entryCount) (h₃ : E.index = E'.index) : E = E' := by
  cases E; cases E'; simp_all

omit [CarrierFlag V] in
theorem Builder.ext' {B B' : Builder V} (h₁ : B.store = B'.store) (h₂ : B.log = B'.log) :
    B = B' := by
  cases B; cases B'; simp_all

namespace Builder

/-- One logged operation. -/
inductive Step : Builder V → Builder V → Prop
  | bindEntry (B : Builder V) (x : ℕ) (v : V) : Step B (B.bindEntry x v)
  | writeSlot (B : Builder V) (i s : ℕ) (o : Option V) : Step B (B.writeSlot i s o)
  | registerFrame (B : Builder V) (epoch n : ℕ) : Step B (B.registerFrame epoch n)
  | reslot (B : Builder V) {i : ℕ} {f : Frame V} (hf : B.store.index.frames[i]? = some f)
      {slots : List (Option V)} {k : ℕ} (hp : slots.Perm (f.slots ++ List.replicate k none)) :
      Step B (B.reslot i slots)

/-- A logged operation keeps the counts exact, only appends entries, and pushes records
that undo it. -/
theorem Step.undoes {B B' : Builder V} (hs : Step B B') (h : CarrierInv B.store) :
    CarrierInv B'.store ∧ B.store.entries <+: B'.store.entries ∧
      ∃ rs, B'.log = rs ++ B.log ∧ B'.store.index.undoAll rs = B.store.index := by
  cases hs with
  | bindEntry x v => exact ⟨h.bindEntry x v, List.prefix_append _ _, [], rfl, rfl⟩
  | writeSlot i s o =>
    unfold Builder.writeSlot
    split
    · exact ⟨h, List.prefix_refl _, [], rfl, rfl⟩
    · next old hb =>
      obtain ⟨f, hf, hsl⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨h.writeSlot i s o, List.prefix_refl _, [.slot i s old], rfl,
        write_write_self h.index hf hsl o⟩
  | registerFrame epoch n =>
    exact ⟨h.registerFrame epoch n, List.prefix_refl _, [.registration _], rfl,
      register_recycle epoch n⟩
  | reslot hf hp =>
    unfold Builder.reslot
    rw [hf]
    exact ⟨h.reslot hf hp, List.prefix_refl _, [.schema _ _], rfl, reslot_replace h.index hf _⟩

/-- **Rollback restores the store.** After any history of logged operations, rolling
back to a checkpoint gives back the store at the checkpoint, every count included, and
the undo log at the checkpoint. -/
theorem rollback_restores {B B' : Builder V} (h : CarrierInv B.store)
    (hist : Relation.ReflTransGen Step B B') : B'.rollback B.checkpoint = B := by
  have claim : CarrierInv B'.store ∧ B.store.entries <+: B'.store.entries ∧
      ∃ rs, B'.log = rs ++ B.log ∧ B'.store.index.undoAll rs = B.store.index := by
    induction hist with
    | refl => exact ⟨h, List.prefix_refl _, [], rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨hinv, hpre, rs, hlog, hundo⟩ := ih
      obtain ⟨hinv', hpre', rs', hlog', hundo'⟩ := step.undoes hinv
      refine ⟨hinv', hpre.trans hpre', rs' ++ rs, by rw [hlog', hlog, List.append_assoc], ?_⟩
      rw [FrameIndex.undoAll_append, hundo', hundo]
  obtain ⟨-, hpre, rs, hlog, hundo⟩ := claim
  obtain ⟨hentries, hcount⟩ := restoreEntries_mark h
    (E' := { B'.store with index := B'.store.index.undoAll rs }) hpre
  have hlen : B'.log.length - B.checkpoint.logLen = rs.length := by
    show B'.log.length - B.log.length = rs.length
    rw [hlog, List.length_append, Nat.add_sub_cancel]
  have htake : B'.log.take (B'.log.length - B.checkpoint.logLen) = rs := by
    rw [hlen, hlog, List.take_left' rfl]
  have hdrop : B'.log.drop (B'.log.length - B.checkpoint.logLen) = B.log := by
    rw [hlen, hlog, List.drop_left' rfl]
  apply Builder.ext'
  · apply Store.ext'
    · simp only [Builder.rollback, htake]; exact hentries
    · simp only [Builder.rollback, htake]; exact hcount
    · simp only [Builder.rollback, htake, Store.restoreEntries]; exact hundo
  · simp only [Builder.rollback, hdrop]

end Builder

/-! ## Controls -/

namespace Controls

/-- A value as a runtime holds it: a term with its structural facts, either validated or
not yet computed.  An unvalidated value may carry a list; a validated one carries a list
exactly when its term holds the tag. -/
structure Atomic where
  term : Tm
  valid : Bool

instance : CarrierFlag Atomic where
  term := Atomic.term
  mayCarry a := !a.valid || hasTag a.term
  mayCarry_sound a h := by
    have h' : a.valid = true ∧ hasTag a.term = false := by simpa using h
    exact (hasTag_eq_false_iff _).mp h'.2

/-- A validated value. -/
def val (t : Tm) : Atomic := ⟨t, true⟩

/-- A value whose structural facts are not computed. -/
def raw (t : Tm) : Atomic := ⟨t, false⟩

/-- `[1 | $k]`: the partial list with head `1` and tail `$k`, as a cell. -/
def openTail (k : ℕ) : Tm := .cell (.sym 1) (.var k)

/-- `(f $0)`. -/
def wrap0 : Tm := .expr [.sym 9, .var 0]

/-- `(f (1 2))`. -/
def wrapList : Tm := .expr [.sym 9, .expr [.sym 1, .sym 2]]

/-- `(f [1 | $k])`. -/
def wrapOpen (k : ℕ) : Tm := .expr [.sym 9, openTail k]

/-- No variable is a frame slot. -/
def noFrames : ℕ → Option (ℕ × ℕ) := fun _ => none

/-- `$2` is slot `0` of the frame at epoch `7`. -/
def slotOf2 : ℕ → Option (ℕ × ℕ) := fun x => if x = 2 then some (7, 0) else none

/-- Structurally `(f [1 | $k])` never meets `(f (1 2))`, the cell being a three-element
expression; their readings unify, binding `$k` to `(2)`.  Skipping the cell walk here
would turn a success into a failure. -/
theorem open_tail_needs_cells (k : ℕ) :
    (∀ σ : ℕ → Tm, (wrapOpen k).subst σ ≠ wrapList.subst σ) ∧
      ∀ θ : ℕ → PT, Unifies θ (wrapOpen k) wrapList ↔ θ k = .cons (.atom 2) .nil := by
  refine ⟨fun σ e => ?_, fun θ => ?_⟩
  · change Tm.expr [.sym 9, .expr [.tag, .sym 1, σ k]] =
      .expr [.sym 9, .expr [.sym 1, .sym 2]] at e
    simp at e
  · change Agree θ (some (.cons (.atom 9) (.cons (.cons (.atom 1) (.var k)) .nil)))
      (some (.cons (.atom 9) (.cons (.cons (.atom 1) (.cons (.atom 2) .nil)) .nil))) ↔ _
    simp [Agree, PT.subst]

theorem open_tail_unifier (k : ℕ) : ∃ θ : ℕ → PT, Unifies θ (wrapOpen k) wrapList :=
  ⟨fun v => if v = k then .cons (.atom 2) .nil else .var v,
    ((open_tail_needs_cells k).2 _).mpr (by simp)⟩

/-! ### N1: a partial list in a flat entry -/

def n1 : Store Atomic := Store.empty.bindEntry 0 (val (openTail 1))

theorem n1_view : n1.view noFrames = fun x => if x = 0 then some (openTail 1) else none := by
  funext x
  cases x <;> rfl

theorem n1_acyclic : Acyclic (n1.view noFrames) :=
  acyclic_of_rank (fun x => if x = 0 then 1 else 0) fun x t y hx hy => by
    rw [n1_view] at hx
    simp only at hx
    split at hx
    · cases hx
      have : 1 = y := by simpa [openTail, occurs, occursList] using hy
      subst_vars
      decide
    · cases hx

theorem n1_resolves : wrap0.subst (resolve (n1.view noFrames) n1_acyclic) = wrapOpen 1 := by
  have h1 := resolve_of_none n1_acyclic (x := 1) rfl
  have h0 := resolve_of_some n1_acyclic (x := 0) (t := openTail 1) rfl
  show Tm.expr [.sym 9, resolve _ n1_acyclic 0] = _
  rw [h0]
  show Tm.expr [.sym 9, .expr [.tag, .sym 1, resolve _ n1_acyclic 1]] = _
  rw [h1]
  rfl

/-- **N1.** A partial list bound in a flat entry makes the count nonzero, although the
endpoint `(f $0)` has a clear flag.  The cell is reachable through `$0`, and against
`(f (1 2))` structural matching of the resolved endpoint fails where the reference
succeeds: the walk is necessary. -/
theorem n1_control :
    CarrierInv n1 ∧ n1.entryCount = 1 ∧ ¬ SummaryZero n1 ∧
      mayCarry (val wrap0) = false ∧ ReachesCell (n1.view noFrames) wrap0 ∧
      wrap0.subst (resolve (n1.view noFrames) n1_acyclic) = wrapOpen 1 ∧
      (∀ σ : ℕ → Tm, (wrapOpen 1).subst σ ≠ wrapList.subst σ) ∧
      ∃ θ : ℕ → PT, Unifies θ (wrapOpen 1) wrapList :=
  ⟨CarrierInv.empty.bindEntry 0 _, rfl, by decide, rfl,
    ⟨openTail 1, .elem (x := .var 0) (by simp) (.bound rfl (.refl _)), _, _, rfl⟩,
    n1_resolves, (open_tail_needs_cells 1).1, open_tail_unifier 1⟩

/-! ### N2: a partial list nested inside a compound -/

/-- `(pair a [1 | $1])`. -/
def pairOpen : Tm := .expr [.sym 7, .sym 8, openTail 1]

/-- `(pair a (1 2))`. -/
def pairList : Tm := .expr [.sym 7, .sym 8, .expr [.sym 1, .sym 2]]

def n2 : Store Atomic := Store.empty.bindEntry 0 (val pairOpen)

theorem pair_needs_cells :
    (∀ σ : ℕ → Tm, pairOpen.subst σ ≠ pairList.subst σ) ∧
      ∀ θ : ℕ → PT, Unifies θ pairOpen pairList ↔ θ 1 = .cons (.atom 2) .nil := by
  refine ⟨fun σ e => ?_, fun θ => ?_⟩
  · change Tm.expr [.sym 7, .sym 8, .expr [.tag, .sym 1, σ 1]] =
      .expr [.sym 7, .sym 8, .expr [.sym 1, .sym 2]] at e
    simp at e
  · change Agree θ
      (some (.cons (.atom 7) (.cons (.atom 8) (.cons (.cons (.atom 1) (.var 1)) .nil))))
      (some (.cons (.atom 7) (.cons (.atom 8)
        (.cons (.cons (.atom 1) (.cons (.atom 2) .nil)) .nil)))) ↔ _
    simp [Agree, PT.subst]

/-- **N2.** The flag of a compound holding a partial list is set, so the count is one;
the cell is reachable from `$0`, and structural matching of the resolved `$0` against
`(pair a (1 2))` fails where the reference binds `$1` to `(2)`. -/
theorem n2_control :
    CarrierInv n2 ∧ n2.entryCount = 1 ∧ ¬ SummaryZero n2 ∧
      ReachesCell (n2.view noFrames) (.var 0) ∧
      (∀ σ : ℕ → Tm, pairOpen.subst σ ≠ pairList.subst σ) ∧
      ∃ θ : ℕ → PT, Unifies θ pairOpen pairList :=
  ⟨CarrierInv.empty.bindEntry 0 _, rfl, by decide,
    ⟨openTail 1, .bound rfl (.elem (by simp) (.refl _)), _, _, rfl⟩,
    pair_needs_cells.1,
    ⟨fun v => if v = 1 then .cons (.atom 2) .nil else .var v,
      (pair_needs_cells.2 _).mpr (by simp)⟩⟩

/-! ### N3: a chain of variables ending in a frame slot -/

def n3 : Store Atomic :=
  (((Store.empty.bindEntry 0 (val (.var 1))).bindEntry 1 (val (.var 2))).registerFrame 7 1).writeSlot
    0 0 (some (val (openTail 3)))

theorem n3_inv : CarrierInv n3 :=
  (((CarrierInv.empty.bindEntry 0 _).bindEntry 1 _).registerFrame 7 1).writeSlot 0 0 _

/-- **N3.** `$0 → $1 → $2`, with `$2` a frame slot holding `[1 | $3]`: no flat entry
carries a list, the frame does, and its count alone makes the summary nonzero.  The cell
is three hops from `(f $0)`. -/
theorem n3_control :
    CarrierInv n3 ∧ n3.entryCount = 0 ∧ n3.index.total = 1 ∧ ¬ SummaryZero n3 ∧
      ReachesCell (n3.view slotOf2) wrap0 ∧
      (∀ σ : ℕ → Tm, (wrapOpen 3).subst σ ≠ wrapList.subst σ) ∧
      ∃ θ : ℕ → PT, Unifies θ (wrapOpen 3) wrapList :=
  ⟨n3_inv, rfl, rfl, by decide,
    ⟨openTail 3, .elem (x := .var 0) (by simp)
      (.bound rfl (.bound rfl (.bound rfl (.refl _)))), _, _, rfl⟩,
    (open_tail_needs_cells 3).1, open_tail_unifier 3⟩

/-! ### N4: rollback restores the counts -/

def b0 : Builder Atomic := ⟨Store.empty, []⟩

/-- A frame at epoch `7` whose one slot holds `[1 | $1]`. -/
def b1 : Builder Atomic := (b0.registerFrame 7 1).writeSlot 0 0 (some (val (openTail 1)))

/-- The frame's schema grows to two slots and the new slot receives a partial list. -/
def b2 : Builder Atomic :=
  (b1.reslot 0 [some (val (openTail 1)), none]).writeSlot 0 1 (some (val (openTail 1)))

/-- The slot holding the partial list is overwritten by `42`. -/
def b3 : Builder Atomic := b1.writeSlot 0 0 (some (val (.sym 42)))

theorem b1_history : Relation.ReflTransGen Builder.Step b0 b1 :=
  .tail (.single (.registerFrame b0 7 1)) (.writeSlot _ 0 0 _)

theorem b1_inv : CarrierInv b1.store :=
  (CarrierInv.empty.registerFrame 7 1).writeSlot 0 0 _

/-- **N4.** Counts go `0 → 1 → 0` across a flat entry and across a new frame, `1 → 2 → 1`
across a schema growth, and `1 → 0 → 1` across an overwrite; each rollback gives back
the store at its checkpoint, and after the last one the summary is nonzero again, so
the walk runs. -/
theorem n4_control :
    (b0.bindEntry 0 (val (openTail 1))).store.entryCount = 1 ∧
      (b0.bindEntry 0 (val (openTail 1))).rollback b0.checkpoint = b0 ∧
      b1.store.index.total = 1 ∧ b1.rollback b0.checkpoint = b0 ∧
      b2.store.index.total = 2 ∧ b2.rollback b1.checkpoint = b1 ∧
      (b2.rollback b1.checkpoint).store.index.total = 1 ∧
      b3.store.index.total = 0 ∧ SummaryZero b3.store ∧ b3.rollback b1.checkpoint = b1 ∧
      ¬ SummaryZero (b3.rollback b1.checkpoint).store := by
  have r1 : b1.rollback b0.checkpoint = b0 :=
    Builder.rollback_restores CarrierInv.empty b1_history
  have r2 : b2.rollback b1.checkpoint = b1 :=
    Builder.rollback_restores b1_inv
      (.tail (.single (.reslot b1 (f := ⟨7, [some (val (openTail 1))], 1⟩) rfl
        (k := 1) (List.Perm.refl _))) (.writeSlot _ 0 1 _))
  have r3 : b3.rollback b1.checkpoint = b1 :=
    Builder.rollback_restores b1_inv (.single (.writeSlot b1 0 0 _))
  refine ⟨rfl, Builder.rollback_restores CarrierInv.empty (.single (.bindEntry b0 0 _)),
    rfl, r1, rfl, r2, by rw [r2]; rfl, rfl, by decide, r3, by rw [r3]; decide⟩

/-! ### N5: compaction remaps its checkpoints -/

/-- An unreachable partial list at `$5`, then the reachable value `$0 = 3`. -/
def e5 : Store Atomic := (Store.empty.bindEntry 5 (val (openTail 1))).bindEntry 0 (val (.sym 3))

/-- The unreachable value `$5 = 3`, then a reachable partial list at `$0`. -/
def e6 : Store Atomic := (Store.empty.bindEntry 5 (val (.sym 3))).bindEntry 0 (val (openTail 1))

/-- Compaction keeps only the second entry. -/
def keepSecond : List Bool := [false, true]

/-- The checkpoint taken after the first entry. -/
def mark1 (E : Store Atomic) : Mark := ⟨1, E.entryCount != 0⟩

/-- **N5.** Compaction drops an unreachable carrier and recounts; the checkpoint taken
after it is remapped below the kept entries, so rolling back to it restores an exact
count.  Kept as it was, the checkpoint taken after a carrier-free entry would cover a
younger carrier with a clear bit, and rolling back to it would break the summary. -/
theorem n5_control :
    (e5.compact keepSecond).entryCount = 0 ∧
      (mark1 (Store.empty.bindEntry 5 (val (openTail 1)))).compact e5.entries keepSecond =
        ⟨0, false⟩ ∧
      CarrierInv ((e5.compact keepSecond).restoreEntries
        ((mark1 (Store.empty.bindEntry 5 (val (openTail 1)))).compact e5.entries keepSecond)) ∧
      (e6.compact keepSecond).entryCount = 1 ∧
      ¬ MarkValid (e6.compact keepSecond) (mark1 (Store.empty.bindEntry 5 (val (.sym 3)))) ∧
      ¬ CarrierInv ((e6.compact keepSecond).restoreEntries
        (mark1 (Store.empty.bindEntry 5 (val (.sym 3))))) ∧
      CarrierInv ((e6.compact keepSecond).restoreEntries
        ((mark1 (Store.empty.bindEntry 5 (val (.sym 3)))).compact e6.entries keepSecond)) := by
  have he5 : CarrierInv e5 := (CarrierInv.empty.bindEntry 5 _).bindEntry 0 _
  have he6 : CarrierInv e6 := (CarrierInv.empty.bindEntry 5 _).bindEntry 0 _
  refine ⟨rfl, rfl, (he5.compact _).restoreEntries (markValid_compact e5 keepSecond _).1, rfl,
    fun hm => ?_, fun hi => ?_,
    (he6.compact _).restoreEntries (markValid_compact e6 keepSecond _).1⟩
  · have := hm.2 rfl (0, val (openTail 1)) (by simp [e6, keepSecond, Store.compact, select,
      Store.bindEntry, Store.empty, mark1])
    cases this
  · have := hi.entries
    cases this

/-! ### N6: arena promotion refines flags -/

/-- An unvalidated value: the term `3` holds no tag, but its flag is set. -/
def p0 : Store Atomic := Store.empty.bindEntry 0 (raw (.sym 3))

/-- Its promoted copy: the same term, validated. -/
def p1 : Store Atomic := p0.overwriteEntry 0 (val (.sym 3))

/-- The same in a frame slot. -/
def q0 : Store Atomic := (Store.empty.registerFrame 7 1).writeSlot 0 0 (some (raw (.sym 3)))

def q1 : Store Atomic := q0.writeSlot 0 0 (some (val (.sym 3)))

/-- A validated carrier-free entry, then its de-validation: not a promotion. -/
def r0 : Store Atomic := Store.empty.bindEntry 0 (val (.sym 3))

def r1 : Store Atomic := r0.overwriteEntry 0 (raw (.sym 3))

/-- **N6.** An unvalidated value counts as a possible carrier; promotion to a validated
copy moves the count from one to zero, in an entry and in a slot, and keeps every
checkpoint truthful.  The converse write, which sets a flag below a checkpoint whose bit
is clear, makes the checkpoint untruthful: rolling back to it would leave a count of zero
beside a value whose flag is set. -/
theorem n6_control :
    p0.entryCount = 1 ∧ p1.entryCount = 0 ∧ CarrierInv p1 ∧ SummaryZero p1 ∧
      MarkValid p1 p0.mark ∧
      q0.index.total = 1 ∧ q1.index.total = 0 ∧ CarrierInv q1 ∧
      CarrierInv r1 ∧ r1.entryCount = 1 ∧ ¬ MarkValid r1 r0.mark ∧
      ¬ CarrierInv (r1.restoreEntries r0.mark) := by
  have hp0 : CarrierInv p0 := CarrierInv.empty.bindEntry 0 _
  have hr0 : CarrierInv r0 := CarrierInv.empty.bindEntry 0 _
  refine ⟨rfl, rfl, hp0.overwriteEntry 0 _, by decide,
    (markValid_mark hp0).overwriteEntry_refine (x := 0) (old := raw (.sym 3)) rfl
      (fun _ => rfl),
    rfl, rfl, ((CarrierInv.empty.registerFrame 7 1).writeSlot 0 0 _).writeSlot 0 0 _,
    hr0.overwriteEntry 0 _, rfl, fun hm => ?_, fun hi => ?_⟩
  · have := hm.2 rfl (0, raw (.sym 3)) (by simp [r1, r0, Store.overwriteEntry,
      Store.bindEntry, Store.empty, Store.mark])
    cases this
  · have := hi.entries
    cases this

/-! ### The invariant is the license -/

/-- A slot holding a partial list written around the counted write. -/
def bypass : Store Atomic := ⟨[(0, val (.var 2))], 0, ⟨[⟨7, [some (val (openTail 1))], 0⟩], 0⟩⟩

/-- **The count alone licenses nothing.** A store whose counts read zero, but whose slot
was written around the counted write, reaches a cell from `(f $0)`: the exactness of the
counts, `CarrierInv`, is what makes a zero summary mean the absence of cells. -/
theorem bypass_control :
    SummaryZero bypass ∧ ¬ CarrierInv bypass ∧ ReachesCell (bypass.view slotOf2) wrap0 := by
  refine ⟨by decide, fun h => ?_,
    ⟨openTail 1, .elem (x := .var 0) (by simp) (.bound rfl (.bound rfl (.refl _))),
      _, _, rfl⟩⟩
  have := h.index.frames _ (List.mem_singleton_self _)
  cases this

/-! ### A cyclic store -/

/-- `$0 = (f $0)`. -/
def cyc : Store Atomic := Store.empty.bindEntry 0 (val wrap0)

/-- **A cyclic store is excluded.** `$0 = (f $0)` holds no list, and its summary is zero,
yet it is not acyclic and no assignment of terms resolves it: the resolution the
structural matcher works on does not exist, so the summary alone cannot license it. -/
theorem cyclic_control :
    CarrierInv cyc ∧ SummaryZero cyc ∧ ¬ Acyclic (cyc.view noFrames) ∧
      ¬ ∃ r : ℕ → Tm, r 0 = wrap0.subst r := by
  refine ⟨CarrierInv.empty.bindEntry 0 _, by decide, fun h => ?_, fun ⟨r, hr⟩ => ?_⟩
  · exact acc_irrefl (h.apply 0) ⟨wrap0, rfl, rfl⟩
  · have e : r 0 = .expr [.sym 9, r 0] := hr
    have := congrArg sizeOf e
    simp at this
    omega

/-! ### A store the theorems apply to -/

/-- `$0 = (5 $1)`, `$1 = $2`, and the slot `$2` holds `3`: no list anywhere. -/
def pos : Store Atomic :=
  (((Store.empty.bindEntry 0 (val (.expr [.sym 5, .var 1]))).bindEntry 1 (val (.var 2))).registerFrame
    7 1).writeSlot 0 0 (some (val (.sym 3)))

theorem pos_view : pos.view slotOf2 = fun x =>
    if x = 0 then some (.expr [.sym 5, .var 1]) else if x = 1 then some (.var 2)
    else if x = 2 then some (.sym 3) else none := by
  funext x
  rcases x with _ | _ | _ | x <;> rfl

theorem pos_acyclic : Acyclic (pos.view slotOf2) :=
  acyclic_of_rank (fun x => if x = 0 then 3 else if x = 1 then 2 else if x = 2 then 1 else 0)
    fun x t y hx hy => by
      rw [pos_view] at hx
      rcases x with _ | _ | _ | x
      · cases hx
        have : 1 = y := by simpa [occurs, occursList] using hy
        subst this; decide
      · cases hx
        have : 2 = y := by simpa [occurs, occursList] using hy
        subst this; decide
      · cases hx
        simp [occurs] at hy
      · simp at hx

/-- `(f ($4 3))`. -/
def pattern4 : Tm := .expr [.sym 9, .expr [.var 4, .sym 3]]

/-- **Positive control.**  A store with bindings in flat entries and in a slot, none
holding a list: the summary is zero and the store is acyclic.  `(f $0)` resolves to
`(f (5 3))` and `(f ($4 3))` to itself; they unify structurally, binding `$4` to `5`, and
the theorem turns that into a unifier of their readings. -/
theorem pos_control :
    CarrierInv pos ∧ SummaryZero pos ∧
      wrap0.subst (resolve (pos.view slotOf2) pos_acyclic) =
        .expr [.sym 9, .expr [.sym 5, .sym 3]] ∧
      pattern4.subst (resolve (pos.view slotOf2) pos_acyclic) = pattern4 ∧
      (∃ σ : ℕ → Tm, (wrap0.subst (resolve (pos.view slotOf2) pos_acyclic)).subst σ =
        (pattern4.subst (resolve (pos.view slotOf2) pos_acyclic)).subst σ) ∧
      ∃ θ : ℕ → PT, Unifies θ (wrap0.subst (resolve (pos.view slotOf2) pos_acyclic))
        (pattern4.subst (resolve (pos.view slotOf2) pos_acyclic)) := by
  have hinv : CarrierInv pos :=
    (((CarrierInv.empty.bindEntry 0 _).bindEntry 1 _).registerFrame 7 1).writeSlot 0 0 _
  have hzero : SummaryZero pos := by decide
  have hexact := structural_unify_exact_of_summaryZero (left := val wrap0)
    (right := val pattern4) hinv hzero pos_acyclic rfl rfl
  have h4 := resolve_of_none pos_acyclic (x := 4) rfl
  have h2 := resolve_of_some pos_acyclic (x := 2) (t := .sym 3) rfl
  have h1 := resolve_of_some pos_acyclic (x := 1) (t := .var 2) rfl
  have h0 := resolve_of_some pos_acyclic (x := 0) (t := .expr [.sym 5, .var 1]) rfl
  have left : wrap0.subst (resolve (pos.view slotOf2) pos_acyclic) =
      .expr [.sym 9, .expr [.sym 5, .sym 3]] := by
    show Tm.expr [.sym 9, resolve _ pos_acyclic 0] = _
    rw [h0]
    show Tm.expr [.sym 9, .expr [.sym 5, resolve _ pos_acyclic 1]] = _
    rw [h1]
    show Tm.expr [.sym 9, .expr [.sym 5, resolve _ pos_acyclic 2]] = _
    rw [h2]
    rfl
  have right : pattern4.subst (resolve (pos.view slotOf2) pos_acyclic) = pattern4 := by
    show Tm.expr [.sym 9, .expr [resolve _ pos_acyclic 4, .sym 3]] = _
    rw [h4]
    rfl
  have unifier : ∃ σ : ℕ → Tm, (wrap0.subst (resolve (pos.view slotOf2) pos_acyclic)).subst σ =
      (pattern4.subst (resolve (pos.view slotOf2) pos_acyclic)).subst σ := by
    refine ⟨fun v => if v = 4 then .sym 5 else .var v, ?_⟩
    rw [left, right]
    rfl
  exact ⟨hinv, hzero, left, right, unifier, hexact.2.mp unifier⟩

end Controls

end Mettapedia.Machines.Cursor.ListCarrierSummary
