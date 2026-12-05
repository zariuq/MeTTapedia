module

public import Mettapedia.GSLT.Dynamics.StoreReachability
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Set.Operations

/-!
# Rooted copying collection of immutable constructor heaps

A heap holds immutable constructor nodes: a cell holds a constructor tag and a list of
children, each a reference to a cell or an immediate.  The meaning of a reference is the
finite tree it unfolds to (`Child.Denotes`).  Meanings are unique
(`Child.Denotes.functional`), and when every child of a cell is strictly older than the
cell under a well-founded age order, every allocated cell has one
(`WellAged.denotes_exists`).

## Part 1: rooted copying collection preserves meaning

A copying collection with root set `R` is a renaming `φ`, injective on the cells reachable
from `R`, together with a new heap whose cell `φ c` holds the node of `c` with every child
reference renamed by `φ`, and nothing else (`Copying`).  Its reachability is exactly the
evacuation of the old pointer graph (`Copying.reach_iff_evacuate`), and a copying collection
exists exactly for the renamings injective on the reachable cells (`copying_exists_iff`).

A computation holds a live state: values held boxed (a reference or an immediate) and
values held unboxed (a constructor tag with its fields, never allocated as a cell).  If
every reference it holds, boxed or as a field, is a root, the renamed live state has the
same meaning, value by value and field by field (`collection_preserves_meaning`,
`collection_preserves_fields`), so every continuation that reads only meanings gives the
same result (`continuation_unchanged`).  The preservation theorem uses only the forwarding
law (`Forwards`), so it also covers collections that merge cells.  Leaving a field out of
the roots is unsound:
whatever collection is performed, the field's cell is not copied, and its address holds a
survivor or nothing (`omitted_field_changes_meaning`, `omitted_field_reuse`).

## Part 2: marks, tail collection, handoff, and regions

An abstract machine allocates at a monotone allocation point.  Its plain transitions
(`Plain`) allocate, compute, call, and return: a non-tail call begins a fresh mark at the
allocation point, a return restores the caller's mark, and a returned value may be unboxed
(a handoff) and passed on as an argument.  Two transitions collect (`Step`): a tail call
collects at the current mark with its arguments, boxed or unboxed, as roots; a region end
collects at the region start with the returned value, or its fields, as roots.

Every transition keeps the machine sound (`Step.sound`): callers hold only cells older than
the current mark, and older cells never refer to younger ones.  Hence at each collection
the roots cover every held reference not older than the boundary
(`Sound.tailCollect_covered`, `Sound.regionEnd_covered`), and the collection preserves the
meaning of every frame: each step means, frame by frame, what a plain step means
(`tailCollect_preserves_meaning`, `regionEnd_preserves_meaning`, `Step.simulates`).  A
tail collection fed by a handoff whose roots are only the boxed arguments misses the
handed-off field (`handoff_boxed_roots_uncovered`) and changes the meaning of the
arguments whatever it copies (`handoff_boxed_roots_changes_meaning`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RootedCopyingCollection

open Mettapedia.GSLT.Dynamics.StoreReachability

/-! ## Heaps of immutable constructor nodes -/

/-- A child of a constructor node: a reference to a cell, or an immediate. -/
inductive Child (Cell Imm : Type) where
  | ref (c : Cell)
  | imm (x : Imm)

/-- A constructor node: a tag and its fields. -/
structure Node (Tag Cell Imm : Type) where
  tag : Tag
  fields : List (Child Cell Imm)

/-- A heap: an allocated cell holds a constructor node. -/
abbrev Heap (Tag Cell Imm : Type) := Cell → Option (Node Tag Cell Imm)

/-- Meanings: finite trees of constructors over immediates. -/
inductive Tree (Tag Imm : Type) where
  | imm (x : Imm)
  | node (tag : Tag) (children : List (Tree Tag Imm))

variable {Tag Cell Cell' Imm : Type}

/-- The node has a field referring to `c`. -/
def Node.Refers (n : Node Tag Cell Imm) (c : Cell) : Prop := Child.ref c ∈ n.fields

/-- The pointer graph of a heap, with root set `R`. -/
def graph (h : Heap Tag Cell Imm) (R : Cell → Prop) : Store Cell where
  pointsTo c c' := ∃ n, h c = some n ∧ n.Refers c'
  root := R

/-- `Child.Denotes h x t`: in heap `h`, `x` means the tree `t`.  An immediate means itself;
a reference means the constructor of its cell applied to the meanings of the fields. -/
inductive Child.Denotes (h : Heap Tag Cell Imm) : Child Cell Imm → Tree Tag Imm → Prop
  | imm (x : Imm) : Child.Denotes h (.imm x) (.imm x)
  | ref {c : Cell} {n : Node Tag Cell Imm} {ts : List (Tree Tag Imm)} :
      h c = some n → List.Forall₂ (Child.Denotes h) n.fields ts →
      Child.Denotes h (.ref c) (.node n.tag ts)

/-- A node means its constructor applied to the meanings of its fields. -/
def Node.Denotes (h : Heap Tag Cell Imm) (n : Node Tag Cell Imm) (t : Tree Tag Imm) : Prop :=
  ∃ ts, List.Forall₂ (Child.Denotes h) n.fields ts ∧ t = .node n.tag ts

theorem Child.denotes_ref_iff {h : Heap Tag Cell Imm} {c : Cell} {t : Tree Tag Imm} :
    Child.Denotes h (.ref c) t ↔ ∃ n, h c = some n ∧ n.Denotes h t := by
  constructor
  · intro d
    cases d with
    | ref hc hs => exact ⟨_, hc, _, hs, rfl⟩
  · rintro ⟨n, hc, ts, hs, rfl⟩
    exact .ref hc hs

theorem Child.denotes_imm_iff {h : Heap Tag Cell Imm} {x : Imm} {t : Tree Tag Imm} :
    Child.Denotes h (.imm x) t ↔ t = .imm x := by
  constructor
  · intro d
    cases d
    rfl
  · rintro rfl
    exact .imm x

/-- A child has at most one meaning. -/
theorem Child.Denotes.functional {h : Heap Tag Cell Imm} :
    ∀ {x : Child Cell Imm} {t u : Tree Tag Imm},
      Child.Denotes h x t → Child.Denotes h x u → t = u
  | _, _, _, .imm _, .imm _ => rfl
  | _, _, _, .ref hc hs, .ref hc' hs' => by
      rw [hc] at hc'
      cases hc'
      congr 1
      exact go hs hs'
where
  go : ∀ {fs : List (Child Cell Imm)} {ts us : List (Tree Tag Imm)},
      List.Forall₂ (Child.Denotes h) fs ts → List.Forall₂ (Child.Denotes h) fs us → ts = us
    | _, _, _, .nil, .nil => rfl
    | _, _, _, .cons a as, .cons b bs => by rw [Child.Denotes.functional a b, go as bs]

/-- Every child of an allocated cell is allocated and strictly older than the cell. -/
def WellAged (h : Heap Tag Cell Imm) (older : Cell → Cell → Prop) : Prop :=
  ∀ c n, h c = some n → ∀ c', n.Refers c' → older c' c ∧ h c' ≠ none

private theorem exists_forall₂ {α β : Type*} {P : α → β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, P x y) → ∃ ys, List.Forall₂ P l ys
  | [], _ => ⟨[], .nil⟩
  | x :: l, hl => by
      obtain ⟨y, hy⟩ := hl x List.mem_cons_self
      obtain ⟨ys, hys⟩ := exists_forall₂ fun z hz => hl z (List.mem_cons_of_mem _ hz)
      exact ⟨y :: ys, .cons hy hys⟩

/-- In a well-aged heap every allocated cell has a meaning. -/
theorem WellAged.denotes_exists {h : Heap Tag Cell Imm} {older : Cell → Cell → Prop}
    (aged : WellAged h older) (wf : WellFounded older) :
    ∀ c, h c ≠ none → ∃ t, Child.Denotes h (.ref c) t := by
  intro c
  refine wf.induction c (C := fun c => h c ≠ none → ∃ t, Child.Denotes h (.ref c) t) ?_
  intro c ih hc
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨ts, hts⟩ := exists_forall₂ (P := Child.Denotes h) (l := n.fields) fun x hx => by
    cases x with
    | imm v => exact ⟨_, .imm v⟩
    | ref c' => exact ih c' (aged c n hn c' hx).1 (aged c n hn c' hx).2
  exact ⟨_, .ref hn hts⟩

/-! ## Renaming -/

/-- Rename a reference; immediates are unchanged. -/
def Child.rename (φ : Cell → Cell') : Child Cell Imm → Child Cell' Imm
  | .ref c => .ref (φ c)
  | .imm x => .imm x

/-- Rename every field reference of a node. -/
def Node.rename (φ : Cell → Cell') (n : Node Tag Cell Imm) : Node Tag Cell' Imm :=
  ⟨n.tag, n.fields.map (Child.rename φ)⟩

theorem Node.refers_rename {φ : Cell → Cell'} {n : Node Tag Cell Imm} {d : Cell'} :
    (n.rename φ).Refers d ↔ ∃ c, n.Refers c ∧ φ c = d := by
  simp only [Node.Refers, Node.rename, List.mem_map]
  constructor
  · rintro ⟨x, hx, e⟩
    cases x with
    | ref c => exact ⟨c, hx, by simpa [Child.rename] using e⟩
    | imm v => simp [Child.rename] at e
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, hc, rfl⟩

theorem Node.rename_eq_self {φ : Cell → Cell} {n : Node Tag Cell Imm}
    (fixed : ∀ c, n.Refers c → φ c = c) : n.rename φ = n := by
  obtain ⟨tag, fields⟩ := n
  simp only [Node.rename, Node.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id fields]
  refine List.map_congr_left fun x hx => ?_
  cases x with
  | ref c => simp [Child.rename, fixed c hx]
  | imm v => rfl

/-! ## The forwarding law and copying collection -/

/-- The forwarding law of a collection with roots `R`: every cell `c` reachable from `R`
has its node, with every field reference renamed, at `φ c` in the new heap. -/
def Forwards (h : Heap Tag Cell Imm) (R : Cell → Prop) (φ : Cell → Cell')
    (h' : Heap Tag Cell' Imm) : Prop :=
  ∀ c, Reach (graph h R) c → h' (φ c) = (h c).map (Node.rename φ)

/-- A copying collection with roots `R`: the forwarding law, a renaming injective on the
reachable cells, and a new heap holding nothing but the copies. -/
structure Copying (h : Heap Tag Cell Imm) (R : Cell → Prop) (φ : Cell → Cell')
    (h' : Heap Tag Cell' Imm) : Prop where
  forwards : Forwards h R φ h'
  injOn : Set.InjOn φ {c | Reach (graph h R) c}
  onlyCopies : ∀ d, h' d ≠ none → ∃ c, Reach (graph h R) c ∧ φ c = d

section Transport

variable {h : Heap Tag Cell Imm} {R : Cell → Prop} {φ : Cell → Cell'}
  {h' : Heap Tag Cell' Imm}

/-- Meanings of reachable children survive the collection. -/
theorem Child.Denotes.forward (fw : Forwards h R φ h') :
    ∀ {x : Child Cell Imm} {t : Tree Tag Imm}, Child.Denotes h x t →
      (∀ c, x = .ref c → Reach (graph h R) c) → Child.Denotes h' (x.rename φ) t
  | _, _, .imm x, _ => .imm x
  | _, _, .ref (c := c) (n := n) hc hs, live =>
      have hr : Reach (graph h R) c := live c rfl
      .ref (n := n.rename φ) (by rw [fw c hr, hc]; rfl)
        (go hs fun c' hc' => .step hr ⟨n, hc, hc'⟩)
where
  go : ∀ {fs : List (Child Cell Imm)} {ts : List (Tree Tag Imm)},
      List.Forall₂ (Child.Denotes h) fs ts → (∀ c, Child.ref c ∈ fs → Reach (graph h R) c) →
      List.Forall₂ (Child.Denotes h') (fs.map (Child.rename φ)) ts
    | _, _, .nil, _ => .nil
    | _, _, .cons hd tl, live =>
        .cons (Child.Denotes.forward fw hd fun c e => live c (List.mem_cons.2 (.inl e.symm)))
          (go tl fun c m => live c (List.mem_cons_of_mem _ m))

/-- Meanings after the collection are meanings before it. -/
theorem Child.Denotes.reflect (fw : Forwards h R φ h') :
    ∀ {y : Child Cell' Imm} {t : Tree Tag Imm}, Child.Denotes h' y t →
      ∀ x : Child Cell Imm, (∀ c, x = .ref c → Reach (graph h R) c) → x.rename φ = y →
      Child.Denotes h x t
  | _, _, .imm v, x, _, e => by
      cases x with
      | ref c => simp [Child.rename] at e
      | imm w =>
        simp only [Child.rename, Child.imm.injEq] at e
        subst e
        exact .imm w
  | _, _, .ref (c := d) (n := n') hd hs, x, live, e => by
      cases x with
      | imm w => simp [Child.rename] at e
      | ref c =>
        simp only [Child.rename, Child.ref.injEq] at e
        have hr := live c rfl
        have hmap : (h c).map (Node.rename φ) = some n' := by rw [← fw c hr, e]; exact hd
        obtain ⟨n, hc, hn⟩ := Option.map_eq_some_iff.mp hmap
        have htag : n'.tag = n.tag := by rw [← hn]; rfl
        rw [htag]
        exact .ref hc (go hs n.fields (fun c' hc' => .step hr ⟨n, hc, hc'⟩) (by rw [← hn]; rfl))
where
  go : ∀ {ys : List (Child Cell' Imm)} {ts : List (Tree Tag Imm)},
      List.Forall₂ (Child.Denotes h') ys ts → ∀ xs : List (Child Cell Imm),
      (∀ c, Child.ref c ∈ xs → Reach (graph h R) c) → xs.map (Child.rename φ) = ys →
      List.Forall₂ (Child.Denotes h) xs ts
    | _, _, .nil, xs, _, e => by
        cases xs with
        | nil => exact .nil
        | cons _ _ => simp at e
    | _, _, .cons hd tl, xs, live, e => by
        cases xs with
        | nil => simp at e
        | cons x xs =>
          simp only [List.map_cons, List.cons.injEq] at e
          exact .cons
            (Child.Denotes.reflect fw hd x
              (fun c ex => live c (List.mem_cons.2 (.inl ex.symm))) e.1)
            (go tl xs (fun c m => live c (List.mem_cons_of_mem _ m)) e.2)

theorem Child.denotes_rename_iff (fw : Forwards h R φ h') {x : Child Cell Imm}
    (live : ∀ c, x = .ref c → Reach (graph h R) c) {t : Tree Tag Imm} :
    Child.Denotes h' (x.rename φ) t ↔ Child.Denotes h x t :=
  ⟨fun d => Child.Denotes.reflect fw d x live rfl, fun d => Child.Denotes.forward fw d live⟩

theorem fields_denote_rename_iff (fw : Forwards h R φ h') :
    ∀ {fs : List (Child Cell Imm)} {ts : List (Tree Tag Imm)},
      (∀ c, Child.ref c ∈ fs → Reach (graph h R) c) →
      (List.Forall₂ (Child.Denotes h') (fs.map (Child.rename φ)) ts ↔
        List.Forall₂ (Child.Denotes h) fs ts)
  | [], _, _ => by simp
  | _ :: _, [], _ => ⟨nofun, nofun⟩
  | x :: fs, t :: ts, live => by
      rw [List.map_cons, List.forall₂_cons, List.forall₂_cons,
        Child.denotes_rename_iff fw (fun c e => live c (List.mem_cons.2 (.inl e.symm))),
        fields_denote_rename_iff fw (fun c m => live c (List.mem_cons_of_mem _ m))]

/-- Everything reached from the roots after a collection obeying the forwarding law is
reached by the evacuation of the old pointer graph. -/
theorem Forwards.reach_of_evacuate (fw : Forwards h R φ h') {d : Cell'}
    (hd : Reach (evacuate φ (graph h R)) d) :
    Reach (graph h' (evacuate φ (graph h R)).root) d :=
  Reach.map (source := evacuate φ (graph h R)) (target := graph h' (evacuate φ (graph h R)).root)
    id (fun _ hr => hr)
    (fun _ _ ⟨x, y, hx, hy, hrx, n, hn, hxy⟩ =>
      ⟨n.rename φ, by subst hx; simp [fw x hrx, hn], hy ▸ Node.refers_rename.2 ⟨y, hxy, rfl⟩⟩) hd

/-- **The collected heap is the evacuation.**  From the renamed roots, the new heap
reaches exactly what `evacuate` reaches. -/
theorem Copying.reach_iff_evacuate (cp : Copying h R φ h') (d : Cell') :
    Reach (graph h' (evacuate φ (graph h R)).root) d ↔ Reach (evacuate φ (graph h R)) d := by
  refine ⟨fun hd => ?_, cp.forwards.reach_of_evacuate⟩
  have edges : ∀ a b, (graph h' (evacuate φ (graph h R)).root).pointsTo (id a) b →
      ∃ o, (evacuate φ (graph h R)).pointsTo a o ∧ id o = b := by
    rintro a b ⟨n', ha, hb⟩
    obtain ⟨x, hrx, rfl⟩ := cp.onlyCopies a (ne_of_eq_of_ne ha (Option.some_ne_none n'))
    change h' (φ x) = some n' at ha
    rw [cp.forwards x hrx] at ha
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y, hy, rfl⟩ := Node.refers_rename.mp hb
    exact ⟨φ y, ⟨x, y, rfl, rfl, hrx, n, hn, hy⟩, rfl⟩
  obtain ⟨d', hd', rfl⟩ := Reach.reflect (source := evacuate φ (graph h R))
    (target := graph h' (evacuate φ (graph h R)).root) id
    (fun c hc => ⟨c, hc, rfl⟩) edges hd
  exact hd'

/-- The new heap reaches exactly the images of the cells reachable from the roots. -/
theorem Copying.reach_iff_image (cp : Copying h R φ h') (d : Cell') :
    Reach (graph h' (evacuate φ (graph h R)).root) d ↔ ∃ c, Reach (graph h R) c ∧ φ c = d := by
  rw [cp.reach_iff_evacuate]
  constructor
  · intro hd
    obtain ⟨c, rfl, hc⟩ := evacuate_reach_inv φ _ hd
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact evacuate_reach_of φ _ hc

/-- With a globally injective renaming, reachability is transported exactly
(`evacuate_reach_iff`). -/
theorem Copying.reach_rename_iff (cp : Copying h R φ h') (hφ : Function.Injective φ)
    (c : Cell) :
    Reach (graph h' (evacuate φ (graph h R)).root) (φ c) ↔ Reach (graph h R) c :=
  (cp.reach_iff_evacuate _).trans (evacuate_reach_iff φ hφ _ c)

/-- A copying collection of a heap whose children are allocated has allocated children. -/
theorem Copying.closed (cp : Copying h R φ h')
    (closed : ∀ c n, h c = some n → ∀ c', n.Refers c' → h c' ≠ none) :
    ∀ d n', h' d = some n' → ∀ d', n'.Refers d' → h' d' ≠ none := by
  intro d n' hd d' hd'
  obtain ⟨c, hr, rfl⟩ := cp.onlyCopies d (ne_of_eq_of_ne hd (Option.some_ne_none n'))
  rw [cp.forwards c hr] at hd
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨c', hc', rfl⟩ := Node.refers_rename.mp hd'
  rw [cp.forwards c' (.step hr ⟨n, hn, hc'⟩)]
  simpa using closed c n hn c' hc'

/-- A copy of a reachable allocated cell is allocated. -/
theorem Forwards.allocated (fw : Forwards h R φ h') {c : Cell} (hr : Reach (graph h R) c)
    (hc : h c ≠ none) : h' (φ c) ≠ none := by
  rw [fw c hr]
  simpa using hc

end Transport

/-! ## Constructing a copying collection -/

/-- The heap of copies read through an origin table: a new cell holds the renamed node of
the cell it was copied from. -/
def copy (h : Heap Tag Cell Imm) (φ : Cell → Cell') (origin : Cell' → Option Cell) :
    Heap Tag Cell' Imm :=
  fun d => (origin d).bind fun c => (h c).map (Node.rename φ)

/-- `origin` names, for each new cell, the reachable cell it copies. -/
def IsOrigin (h : Heap Tag Cell Imm) (R : Cell → Prop) (φ : Cell → Cell')
    (origin : Cell' → Option Cell) : Prop :=
  ∀ d c, origin d = some c ↔ Reach (graph h R) c ∧ φ c = d

theorem IsOrigin.copying {h : Heap Tag Cell Imm} {R : Cell → Prop} {φ : Cell → Cell'}
    {origin : Cell' → Option Cell} (ho : IsOrigin h R φ origin) :
    Copying h R φ (copy h φ origin) where
  forwards c hc := by simp [copy, (ho (φ c) c).2 ⟨hc, rfl⟩]
  injOn c₁ h₁ c₂ h₂ e :=
    Option.some.inj (((ho (φ c₁) c₁).2 ⟨h₁, rfl⟩).symm.trans ((ho (φ c₁) c₂).2 ⟨h₂, e.symm⟩))
  onlyCopies d hd := by
    cases e : origin d with
    | none => simp [copy, e] at hd
    | some c => exact ⟨c, (ho d c).1 e⟩

/-- A copying collection with roots `R` and renaming `φ` exists exactly when `φ` is
injective on the cells reachable from `R`. -/
theorem copying_exists_iff {h : Heap Tag Cell Imm} {R : Cell → Prop} {φ : Cell → Cell'} :
    (∃ h' : Heap Tag Cell' Imm, Copying h R φ h') ↔ Set.InjOn φ {c | Reach (graph h R) c} := by
  classical
  constructor
  · rintro ⟨_, cp⟩
    exact cp.injOn
  · intro inj
    let origin : Cell' → Option Cell := fun d =>
      if hd : ∃ c, Reach (graph h R) c ∧ φ c = d then some hd.choose else none
    refine ⟨copy h φ origin, IsOrigin.copying fun d c => ?_⟩
    by_cases hd : ∃ c, Reach (graph h R) c ∧ φ c = d
    · simp only [origin, hd, ↓reduceDIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact hd.choose_spec
      · rintro ⟨hc, rfl⟩
        exact inj hd.choose_spec.1 hc hd.choose_spec.2
    · simp only [origin, hd, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hc => hd ⟨c, hc⟩

/-! ## Live states -/

/-- A value held by a computation: boxed (a reference or an immediate), or unboxed (a
constructor tag with its fields, not allocated as a cell). -/
inductive Held (Tag Cell Imm : Type) where
  | boxed (x : Child Cell Imm)
  | unboxed (n : Node Tag Cell Imm)

/-- The held value refers to `c`, boxed or as a field. -/
def Held.Refers : Held Tag Cell Imm → Cell → Prop
  | .boxed x, c => x = .ref c
  | .unboxed n, c => n.Refers c

/-- The meaning of a held value. -/
def Held.Denotes (h : Heap Tag Cell Imm) : Held Tag Cell Imm → Tree Tag Imm → Prop
  | .boxed x, t => Child.Denotes h x t
  | .unboxed n, t => n.Denotes h t

def Held.rename (φ : Cell → Cell') : Held Tag Cell Imm → Held Tag Cell' Imm
  | .boxed x => .boxed (x.rename φ)
  | .unboxed n => .unboxed (n.rename φ)

/-- The live state of a computation: the values it holds. -/
abbrev LiveState (Tag Cell Imm : Type) := List (Held Tag Cell Imm)

/-- The live state refers to `c`, boxed or as a field. -/
def LiveState.Refers (s : LiveState Tag Cell Imm) (c : Cell) : Prop := ∃ x ∈ s, x.Refers c

/-- The live state means the trees `ts`, value by value. -/
def LiveState.Denotes (h : Heap Tag Cell Imm) (s : LiveState Tag Cell Imm)
    (ts : List (Tree Tag Imm)) : Prop :=
  List.Forall₂ (Held.Denotes h) s ts

def LiveState.rename (φ : Cell → Cell') (s : LiveState Tag Cell Imm) : LiveState Tag Cell' Imm :=
  s.map (Held.rename φ)

theorem LiveState.refers_cons {x : Held Tag Cell Imm} {s : LiveState Tag Cell Imm} {c : Cell} :
    LiveState.Refers (x :: s) c ↔ x.Refers c ∨ LiveState.Refers s c := by
  simp [LiveState.Refers]

theorem Held.refers_rename {φ : Cell → Cell'} {x : Held Tag Cell Imm} {d : Cell'} :
    (x.rename φ).Refers d ↔ ∃ c, x.Refers c ∧ φ c = d := by
  cases x with
  | boxed x =>
    cases x with
    | ref c => simp [Held.rename, Held.Refers, Child.rename]
    | imm v => simp [Held.rename, Held.Refers, Child.rename]
  | unboxed n => exact Node.refers_rename

theorem LiveState.refers_rename {φ : Cell → Cell'} {s : LiveState Tag Cell Imm} {d : Cell'} :
    LiveState.Refers (LiveState.rename φ s) d ↔ ∃ c, LiveState.Refers s c ∧ φ c = d := by
  unfold LiveState.Refers LiveState.rename
  constructor
  · rintro ⟨y, hy, hd⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c, hc, rfl⟩ := Held.refers_rename.1 hd
    exact ⟨c, ⟨x, hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨x, hx, hc⟩, rfl⟩
    exact ⟨x.rename φ, List.mem_map.2 ⟨x, hx, rfl⟩, Held.refers_rename.2 ⟨c, hc, rfl⟩⟩

theorem LiveState.rename_eq_self {φ : Cell → Cell} {s : LiveState Tag Cell Imm}
    (fixed : ∀ c, LiveState.Refers s c → φ c = c) : LiveState.rename φ s = s := by
  conv_rhs => rw [← List.map_id s]
  refine List.map_congr_left fun x hx => ?_
  cases x with
  | boxed x =>
    cases x with
    | ref c => simp [Held.rename, Child.rename, fixed c ⟨_, hx, rfl⟩]
    | imm v => rfl
  | unboxed n =>
    simp only [Held.rename, id]
    rw [Node.rename_eq_self fun c hc => fixed c ⟨_, hx, hc⟩]

/-- A live state has at most one meaning. -/
theorem LiveState.Denotes.functional {h : Heap Tag Cell Imm} {s : LiveState Tag Cell Imm}
    {ts us : List (Tree Tag Imm)} (hts : LiveState.Denotes h s ts)
    (hus : LiveState.Denotes h s us) : ts = us := by
  refine List.right_unique_forall₂' (fun x t u ht hu => ?_) hts hus
  cases x with
  | boxed x => exact Child.Denotes.functional ht hu
  | unboxed n =>
    obtain ⟨vs, hvs, rfl⟩ := ht
    obtain ⟨ws, hws, rfl⟩ := hu
    rw [Child.Denotes.functional.go hvs hws]

/-- In a well-aged heap, a live state whose references are allocated has a meaning. -/
theorem WellAged.liveState_denotes_exists {h : Heap Tag Cell Imm}
    {older : Cell → Cell → Prop} (aged : WellAged h older) (wf : WellFounded older)
    {s : LiveState Tag Cell Imm} (allocated : ∀ c, LiveState.Refers s c → h c ≠ none) :
    ∃ ts, LiveState.Denotes h s ts := by
  refine exists_forall₂ fun x hx => ?_
  have child : ∀ y : Child Cell Imm, (∀ c, y = .ref c → h c ≠ none) →
      ∃ t, Child.Denotes h y t := by
    intro y hy
    cases y with
    | imm v => exact ⟨_, .imm v⟩
    | ref c => exact aged.denotes_exists wf c (hy c rfl)
  cases x with
  | boxed y => exact child y fun c e => allocated c ⟨_, hx, e⟩
  | unboxed n =>
    obtain ⟨ts, hts⟩ := exists_forall₂ (P := Child.Denotes h) (l := n.fields) fun y hy =>
      child y fun c e => allocated c ⟨_, hx, (e ▸ hy : Child.ref c ∈ n.fields)⟩
    exact ⟨_, ts, hts, rfl⟩

section Preservation

variable {h : Heap Tag Cell Imm} {R : Cell → Prop} {φ : Cell → Cell'}
  {h' : Heap Tag Cell' Imm}

theorem Held.denotes_rename_iff (fw : Forwards h R φ h') {x : Held Tag Cell Imm}
    (live : ∀ c, x.Refers c → Reach (graph h R) c) {t : Tree Tag Imm} :
    (x.rename φ).Denotes h' t ↔ x.Denotes h t := by
  cases x with
  | boxed x => exact Child.denotes_rename_iff fw live
  | unboxed n =>
    simp only [Held.rename, Held.Denotes, Node.Denotes, Node.rename]
    exact exists_congr fun ts => and_congr (fields_denote_rename_iff fw live) Iff.rfl

theorem LiveState.denotes_rename_iff (fw : Forwards h R φ h') :
    ∀ {s : LiveState Tag Cell Imm} {ts : List (Tree Tag Imm)},
      (∀ c, LiveState.Refers s c → Reach (graph h R) c) →
      (LiveState.Denotes h' (LiveState.rename φ s) ts ↔ LiveState.Denotes h s ts)
  | [], _, _ => by simp [LiveState.rename, LiveState.Denotes]
  | _ :: _, [], _ => ⟨nofun, nofun⟩
  | x :: s, t :: ts, live => by
      have hx := Held.denotes_rename_iff fw (x := x)
        (fun c hc => live c ⟨x, List.mem_cons_self, hc⟩) (t := t)
      have hs := LiveState.denotes_rename_iff fw (s := s) (ts := ts)
        (fun c ⟨y, hy, hc⟩ => live c ⟨y, List.mem_cons_of_mem _ hy, hc⟩)
      simp only [LiveState.rename, LiveState.Denotes, List.map_cons, List.forall₂_cons] at hs ⊢
      exact and_congr hx hs

/-- **Rooted copying collection preserves meaning.**  If every reference the computation
holds, boxed or as a field, is a root, then after a collection obeying the forwarding law
the renamed live state means what the live state meant, value by value. -/
theorem collection_preserves_meaning (fw : Forwards h R φ h') {s : LiveState Tag Cell Imm}
    (rooted : ∀ c, LiveState.Refers s c → R c) (ts : List (Tree Tag Imm)) :
    LiveState.Denotes h' (LiveState.rename φ s) ts ↔ LiveState.Denotes h s ts :=
  LiveState.denotes_rename_iff fw fun c hc => .root (rooted c hc)

/-- **Field by field.**  The fields of an unboxed value whose references are roots mean,
after the collection, what they meant before. -/
theorem collection_preserves_fields (fw : Forwards h R φ h') {n : Node Tag Cell Imm}
    (rooted : ∀ c, n.Refers c → R c) (ts : List (Tree Tag Imm)) :
    List.Forall₂ (Child.Denotes h') (n.rename φ).fields ts ↔
      List.Forall₂ (Child.Denotes h) n.fields ts :=
  fields_denote_rename_iff fw fun c hc => .root (rooted c hc)

end Preservation

/-- A continuation reads only meanings when any two heaps and live states with a common
meaning give it the same result. -/
def ReadsOnlyMeanings {α : Type*} (k : Heap Tag Cell Imm → LiveState Tag Cell Imm → α) :
    Prop :=
  ∀ h₁ s₁ h₂ s₂ ts, LiveState.Denotes h₁ s₁ ts → LiveState.Denotes h₂ s₂ ts → k h₁ s₁ = k h₂ s₂

/-- Hence a continuation that reads only meanings gives the same result after the
collection. -/
theorem continuation_unchanged {α : Type*} {k : Heap Tag Cell Imm → LiveState Tag Cell Imm → α}
    (hk : ReadsOnlyMeanings k) {h h' : Heap Tag Cell Imm} {R : Cell → Prop} {φ : Cell → Cell}
    (fw : Forwards h R φ h') {s : LiveState Tag Cell Imm}
    (rooted : ∀ c, LiveState.Refers s c → R c) {ts : List (Tree Tag Imm)}
    (hs : LiveState.Denotes h s ts) : k h' (LiveState.rename φ s) = k h s :=
  hk _ _ _ _ ts ((collection_preserves_meaning fw rooted ts).2 hs) hs

/-! ## Examples -/

/-- Constructor tags of the examples. -/
inductive Shape where
  | pair | left | right | dead

/-- Cell 0 holds `left 1`, cell 1 is garbage, cell 2 holds `right 2`. -/
def exampleHeap : Heap Shape ℕ ℕ
  | 0 => some ⟨.left, [.imm 1]⟩
  | 1 => some ⟨.dead, []⟩
  | 2 => some ⟨.right, [.imm 2]⟩
  | _ => none

/-- Cell 2 held boxed, and `pair` held unboxed with a field referring to cell 0. -/
def exampleState : LiveState Shape ℕ ℕ := [.boxed (.ref 2), .unboxed ⟨.pair, [.ref 0]⟩]

def exampleMeaning : List (Tree Shape ℕ) :=
  [.node .right [.imm 2], .node .pair [.node .left [.imm 1]]]

theorem exampleState_denotes : LiveState.Denotes exampleHeap exampleState exampleMeaning := by
  refine .cons ?_ (.cons ?_ .nil)
  · exact Child.denotes_ref_iff.2 ⟨_, rfl, _, .cons (.imm 2) .nil, rfl⟩
  · exact ⟨_, .cons (Child.denotes_ref_iff.2 ⟨_, rfl, _, .cons (.imm 1) .nil, rfl⟩) .nil, rfl⟩

theorem exampleState_refers (c : ℕ) : LiveState.Refers exampleState c ↔ c = 2 ∨ c = 0 := by
  simp [LiveState.Refers, exampleState, Held.Refers, Node.Refers, eq_comm]

/-- No cell of the example heap holds a reference, so reachability is the root set. -/
theorem exampleHeap_reach_iff (R : ℕ → Prop) (c : ℕ) : Reach (graph exampleHeap R) c ↔ R c := by
  refine ⟨fun hc => ?_, Reach.root (S := graph exampleHeap R)⟩
  induction hc with
  | root hr => exact hr
  | step _ e _ =>
    obtain ⟨n, hn, hr⟩ := e
    unfold exampleHeap at hn
    split at hn <;> cases hn <;> simp [Node.Refers] at hr

/-- Renaming of the faithful collection: survivor 2 slides down to 1, 0 stays. -/
def slide : ℕ → ℕ := fun c => if c = 2 then 1 else c

def slideOrigin : ℕ → Option ℕ := fun d => if d = 0 then some 0 else if d = 1 then some 2 else none

/-- **Positive example.**  Rooting both references, the garbage cell 1 is freed, cell 2 is
copied to 1, and the renamed live state means what it meant. -/
theorem rooted_example :
    IsOrigin exampleHeap (LiveState.Refers exampleState) slide slideOrigin ∧
      LiveState.Denotes (copy exampleHeap slide slideOrigin)
        (LiveState.rename slide exampleState) exampleMeaning := by
  have ho : IsOrigin exampleHeap (LiveState.Refers exampleState) slide slideOrigin := by
    intro d c
    rw [exampleHeap_reach_iff, exampleState_refers]
    simp only [slideOrigin, slide]
    split_ifs <;> simp <;> omega
  exact ⟨ho, (collection_preserves_meaning ho.copying.forwards (fun _ hc => hc) _).2
    exampleState_denotes⟩

/-- **Negative example.**  Leave the field's cell 0 out of the roots (root at most the
boxed cell 2).  Whatever copying collection is performed, the renamed live state no longer
means what it meant: cell 0 is not copied, so its image holds the survivor `right 2` or
nothing. -/
theorem omitted_field_changes_meaning {R : ℕ → Prop} (hR : ∀ c, R c → c = 2) {φ : ℕ → ℕ}
    {h' : Heap Shape ℕ ℕ} (cp : Copying exampleHeap R φ h') :
    ¬ LiveState.Denotes h' (LiveState.rename φ exampleState) exampleMeaning := by
  intro hd
  simp only [LiveState.Denotes, LiveState.rename, exampleState, exampleMeaning, List.map_cons,
    List.map_nil, List.forall₂_cons, Held.rename, Held.Denotes, Node.rename, Node.Denotes,
    Child.rename] at hd
  obtain ⟨-, ⟨ts, hts, hteq⟩, -⟩ := hd
  simp only [Tree.node.injEq, true_and] at hteq
  subst hteq
  simp only [List.forall₂_cons] at hts
  obtain ⟨n, hn, _, _, ht⟩ := Child.denotes_ref_iff.mp hts.1
  obtain ⟨c, hc, hφ⟩ := cp.onlyCopies (φ 0) (ne_of_eq_of_ne hn (Option.some_ne_none n))
  have h2 : c = 2 := hR c ((exampleHeap_reach_iff R c).mp hc)
  subst h2
  rw [← hφ, cp.forwards 2 hc] at hn
  simp only [exampleHeap, Option.map_some, Option.some.injEq] at hn
  subst hn
  simp [Node.rename] at ht

/-- The survivor copied to the mark 0, references to uncopied cells left as they were. -/
def toMark : ℕ → ℕ := fun c => if c = 2 then 0 else c

def toMarkOrigin : ℕ → Option ℕ := fun d => if d = 0 then some 2 else none

/-- **Address reuse.**  Rooting only cell 2 and copying it to address 0, the field still
refers to address 0, which now holds the survivor: the unboxed `pair` means
`pair (right 2)` instead of `pair (left 1)`. -/
theorem omitted_field_reuse :
    Copying exampleHeap (· = 2) toMark (copy exampleHeap toMark toMarkOrigin) ∧
      LiveState.Denotes (copy exampleHeap toMark toMarkOrigin)
        (LiveState.rename toMark exampleState)
        [.node .right [.imm 2], .node .pair [.node .right [.imm 2]]] := by
  have ho : IsOrigin exampleHeap (· = 2) toMark toMarkOrigin := by
    intro d c
    rw [exampleHeap_reach_iff]
    simp only [toMarkOrigin, toMark]
    split_ifs <;> simp <;> omega
  refine ⟨ho.copying, .cons ?_ (.cons ?_ .nil)⟩
  · exact Child.denotes_ref_iff.2 ⟨_, rfl, _, .cons (.imm 2) .nil, rfl⟩
  · exact ⟨_, .cons (Child.denotes_ref_iff.2 ⟨_, rfl, _, .cons (.imm 2) .nil, rfl⟩) .nil, rfl⟩

/-! ## Part 2: marks, tail collection, handoff, and regions

Cells are allocation times: the allocation point grows by one at each allocation. -/

section Scheme

variable {Tag Imm : Type}

/-- Below the boundary `b`, cells refer only to cells below `b`: older cells never refer
to younger ones. -/
def Downward (h : Heap Tag ℕ Imm) (b : ℕ) : Prop :=
  ∀ c n, h c = some n → c < b → ∀ c', n.Refers c' → c' < b

/-- A collection at boundary `b` with roots `R`: a copying collection whose roots also
contain every cell older than `b`, which it leaves in place; the new heap lies below the new
allocation point `top'`, which is not below the boundary. -/
structure CollectsAt (b : ℕ) (R : ℕ → Prop) (h : Heap Tag ℕ Imm) (φ : ℕ → ℕ)
    (h' : Heap Tag ℕ Imm) (top' : ℕ) : Prop where
  copying : Copying h (fun c => c < b ∨ R c) φ h'
  old_fixed : ∀ c, c < b → φ c = c
  bounded : ∀ d, h' d ≠ none → d < top'
  boundary_le : b ≤ top'

section CollectsAt

variable {b : ℕ} {R : ℕ → Prop} {h : Heap Tag ℕ Imm} {φ : ℕ → ℕ} {h' : Heap Tag ℕ Imm}
  {top' : ℕ}

/-- The cells older than the boundary are kept as they are. -/
theorem CollectsAt.old_kept (col : CollectsAt b R h φ h' top') (down : Downward h b) {c : ℕ}
    (hc : c < b) : h' c = h c := by
  have hfw := col.copying.forwards c (.root (.inl hc))
  rw [col.old_fixed c hc] at hfw
  rw [hfw]
  cases e : h c with
  | none => rfl
  | some n =>
    simp only [Option.map_some]
    rw [Node.rename_eq_self fun c' hc' => col.old_fixed c' (down c n e hc c' hc')]

/-- Collections at `b` keep every boundary `m ≤ b` downward. -/
theorem CollectsAt.downward (col : CollectsAt b R h φ h' top') (downB : Downward h b) {m : ℕ}
    (hm : m ≤ b) (downM : Downward h m) : Downward h' m := by
  intro c n hc hcm c' hc'
  rw [col.old_kept downB (Nat.lt_of_lt_of_le hcm hm)] at hc
  exact downM c n hc hcm c' hc'

/-- A live state whose references are older than `b` or roots means, after the collection,
what it meant. -/
theorem CollectsAt.frame_meaning (col : CollectsAt b R h φ h' top') {s : LiveState Tag ℕ Imm}
    (cov : ∀ c, LiveState.Refers s c → c < b ∨ R c) (ts : List (Tree Tag Imm)) :
    LiveState.Denotes h' (LiveState.rename φ s) ts ↔ LiveState.Denotes h s ts :=
  collection_preserves_meaning col.copying.forwards cov ts

/-- A live state holding only cells older than `b` is untouched and keeps its meaning. -/
theorem CollectsAt.old_frame_meaning (col : CollectsAt b R h φ h' top')
    {s : LiveState Tag ℕ Imm} (old : ∀ c, LiveState.Refers s c → c < b)
    (ts : List (Tree Tag Imm)) :
    LiveState.Denotes h' s ts ↔ LiveState.Denotes h s ts := by
  have hm := col.frame_meaning (s := s) (fun c hc => .inl (old c hc)) ts
  rwa [LiveState.rename_eq_self fun c hc => col.old_fixed c (old c hc)] at hm

end CollectsAt

/-- A frame: its mark (or region start), and the values it holds. -/
structure Frame (Tag Imm : Type) where
  mark : ℕ
  live : LiveState Tag ℕ Imm

/-- A machine configuration: heap, allocation point, the current frame, and the suspended
callers, innermost first. -/
structure Config (Tag Imm : Type) where
  heap : Heap Tag ℕ Imm
  top : ℕ
  current : Frame Tag Imm
  callers : List (Frame Tag Imm)

def Config.frames (cfg : Config Tag Imm) : List (Frame Tag Imm) := cfg.current :: cfg.callers

/-- The configuration means `ms`, frame by frame. -/
def Config.Denotes (cfg : Config Tag Imm) (ms : List (List (Tree Tag Imm))) : Prop :=
  List.Forall₂ (fun f ts => LiveState.Denotes cfg.heap f.live ts) cfg.frames ms

/-- Each suspended frame holds only cells older than the mark of the frame it called, and
marks descend towards the outermost frame. -/
def Stacked : ℕ → List (Frame Tag Imm) → Prop
  | _, [] => True
  | above, f :: fs =>
      f.mark ≤ above ∧ (∀ c, LiveState.Refers f.live c → c < above) ∧ Stacked f.mark fs

theorem Stacked.below : ∀ {above : ℕ} {fs : List (Frame Tag Imm)}, Stacked above fs →
    ∀ f ∈ fs, f.mark ≤ above ∧ ∀ c, LiveState.Refers f.live c → c < above
  | _, [], _, _, hf => absurd hf List.not_mem_nil
  | _, g :: fs, hs, f, hf => by
      obtain ⟨hm, hr, hs⟩ := hs
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨hm, hr⟩
      · obtain ⟨hm', hr'⟩ := Stacked.below hs f hf
        exact ⟨Nat.le_trans hm' hm, fun c hc => Nat.lt_of_lt_of_le (hr' c hc) hm⟩

/-- The invariant of the scheme.  Cells lie below the allocation point, children of cells
and held references are allocated, older cells never refer to younger ones across any mark,
and callers hold only cells older than the current mark. -/
structure Sound (cfg : Config Tag Imm) : Prop where
  bounded : ∀ c, cfg.heap c ≠ none → c < cfg.top
  closed : ∀ c n, cfg.heap c = some n → ∀ c', n.Refers c' → cfg.heap c' ≠ none
  held : ∀ f ∈ cfg.frames, ∀ c, LiveState.Refers f.live c → cfg.heap c ≠ none
  layered : ∀ f ∈ cfg.frames, Downward cfg.heap f.mark
  mark_le : cfg.current.mark ≤ cfg.top
  stacked : Stacked cfg.current.mark cfg.callers

/-- The transitions that never collect. -/
inductive Plain : Config Tag Imm → Config Tag Imm → Prop
  /-- Allocate a constructor cell at the allocation point; the frame holds it boxed. -/
  | alloc {cfg : Config Tag Imm} (n : Node Tag ℕ Imm)
      (allocated : ∀ c, n.Refers c → cfg.heap c ≠ none) :
      Plain cfg ⟨Function.update cfg.heap cfg.top (some n), cfg.top + 1,
        ⟨cfg.current.mark, .boxed (.ref cfg.top) :: cfg.current.live⟩, cfg.callers⟩
  /-- Replace the values held by the current frame, e.g. by matching, building arguments
  from fields, or dropping values. -/
  | compute {cfg : Config Tag Imm} (s : LiveState Tag ℕ Imm)
      (allocated : ∀ c, LiveState.Refers s c → cfg.heap c ≠ none) :
      Plain cfg ⟨cfg.heap, cfg.top, ⟨cfg.current.mark, s⟩, cfg.callers⟩
  /-- A non-tail call: the callee begins a fresh mark at the allocation point and holds
  its arguments, boxed or unboxed. -/
  | call {cfg : Config Tag Imm} (args : LiveState Tag ℕ Imm)
      (allocated : ∀ c, LiveState.Refers args c → cfg.heap c ≠ none) :
      Plain cfg ⟨cfg.heap, cfg.top, ⟨cfg.top, args⟩, cfg.current :: cfg.callers⟩
  /-- Return a value, boxed or unboxed (a handoff), restoring the caller's mark. -/
  | ret {cfg : Config Tag Imm} {caller : Frame Tag Imm} {rest : List (Frame Tag Imm)}
      (v : Held Tag ℕ Imm) (popped : cfg.callers = caller :: rest)
      (allocated : ∀ c, v.Refers c → cfg.heap c ≠ none) :
      Plain cfg ⟨cfg.heap, cfg.top, ⟨caller.mark, v :: caller.live⟩, rest⟩

/-- The transitions of the scheme. -/
inductive Step : Config Tag Imm → Config Tag Imm → Prop
  | plain {cfg cfg' : Config Tag Imm} : Plain cfg cfg' → Step cfg cfg'
  /-- A tail call collects at the current mark: nothing of the caller is live but the
  arguments, which are the roots, fields of unboxed arguments included. -/
  | tailCollect {cfg : Config Tag Imm} (args : LiveState Tag ℕ Imm) (φ : ℕ → ℕ)
      (h' : Heap Tag ℕ Imm) (top' : ℕ)
      (allocated : ∀ c, LiveState.Refers args c → cfg.heap c ≠ none)
      (collects : CollectsAt cfg.current.mark (LiveState.Refers args) cfg.heap φ h' top') :
      Step cfg ⟨h', top', ⟨cfg.current.mark, LiveState.rename φ args⟩, cfg.callers⟩
  /-- A region ends: the value returned, or its fields when unboxed, are the roots of a
  collection at the region start. -/
  | regionEnd {cfg : Config Tag Imm} {caller : Frame Tag Imm} {rest : List (Frame Tag Imm)}
      (v : Held Tag ℕ Imm) (φ : ℕ → ℕ) (h' : Heap Tag ℕ Imm) (top' : ℕ)
      (popped : cfg.callers = caller :: rest)
      (allocated : ∀ c, v.Refers c → cfg.heap c ≠ none)
      (collects : CollectsAt cfg.current.mark v.Refers cfg.heap φ h' top') :
      Step cfg ⟨h', top', ⟨caller.mark, v.rename φ :: caller.live⟩, rest⟩

section Invariant

variable {cfg : Config Tag Imm}

theorem Sound.callers_below (ok : Sound cfg) :
    ∀ f ∈ cfg.callers, f.mark ≤ cfg.current.mark ∧
      ∀ c, LiveState.Refers f.live c → c < cfg.current.mark :=
  Stacked.below ok.stacked

theorem Sound.marks_le (ok : Sound cfg) : ∀ f ∈ cfg.frames, f.mark ≤ cfg.current.mark := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact Nat.le_refl _
  · exact (ok.callers_below f hf).1

theorem Sound.downward_top (ok : Sound cfg) : Downward cfg.heap cfg.top :=
  fun c n hc _ c' hc' => ok.bounded c' (ok.closed c n hc c' hc')

/-- Every reference held by the frames is older than the boundary `b` or a root. -/
def Covered (b : ℕ) (R : ℕ → Prop) (frames : List (Frame Tag Imm)) : Prop :=
  ∀ f ∈ frames, ∀ c, LiveState.Refers f.live c → c < b ∨ R c

/-- **Tail collection is covered.**  Rooted at its arguments, a tail collection at the
current mark covers everything the computation holds after the tail call. -/
theorem Sound.tailCollect_covered (ok : Sound cfg) (args : LiveState Tag ℕ Imm) :
    Covered cfg.current.mark (LiveState.Refers args)
      (⟨cfg.current.mark, args⟩ :: cfg.callers) := by
  intro f hf c hc
  rcases List.mem_cons.1 hf with rfl | hf
  · exact .inr hc
  · exact .inl ((ok.callers_below f hf).2 c hc)

/-- **Region end is covered.**  Rooted at the returned value (or its fields), a collection
at the region start covers everything the computation holds after the return. -/
theorem Sound.regionEnd_covered (ok : Sound cfg) {caller : Frame Tag Imm}
    {rest : List (Frame Tag Imm)} (popped : cfg.callers = caller :: rest) (v : Held Tag ℕ Imm) :
    Covered cfg.current.mark v.Refers (⟨caller.mark, v :: caller.live⟩ :: rest) := by
  have below := ok.callers_below
  rw [popped] at below
  intro f hf c hc
  rcases List.mem_cons.1 hf with rfl | hf
  · rcases LiveState.refers_cons.1 hc with hc | hc
    · exact .inr hc
    · exact .inl ((below caller List.mem_cons_self).2 c hc)
  · exact .inl ((below f (List.mem_cons_of_mem _ hf)).2 c hc)

private theorem update_allocated {h : Heap Tag ℕ Imm} {a c : ℕ} {n : Node Tag ℕ Imm}
    (hc : h c ≠ none) : Function.update h a (some n) c ≠ none := by
  rw [Function.update_apply]
  split_ifs <;> simp_all

theorem Plain.sound {cfg' : Config Tag Imm} (ok : Sound cfg) : Plain cfg cfg' → Sound cfg'
  | .alloc n allocated => by
      have fresh : cfg.heap cfg.top = none := by
        by_contra hne
        exact Nat.lt_irrefl _ (ok.bounded _ hne)
      have marks : ∀ f ∈ cfg.frames, f.mark ≤ cfg.top :=
        fun f hf => Nat.le_trans (ok.marks_le f hf) ok.mark_le
      refine ⟨?_, ?_, ?_, ?_, ?_, ok.stacked⟩ <;> dsimp only [Config.frames]
      · intro c hc
        simp only [Function.update_apply] at hc
        split_ifs at hc with e
        · omega
        · exact Nat.lt_succ_of_lt (ok.bounded c hc)
      · intro c m hc c' hc'
        simp only [Function.update_apply] at hc
        split_ifs at hc with e
        · cases hc
          exact update_allocated (allocated c' hc')
        · exact update_allocated (ok.closed c m hc c' hc')
      · intro f hf c hc
        rcases List.mem_cons.1 hf with rfl | hf
        · rcases LiveState.refers_cons.1 hc with hc | hc
          · cases hc
            simp
          · exact update_allocated (ok.held _ List.mem_cons_self c hc)
        · exact update_allocated (ok.held f (List.mem_cons_of_mem _ hf) c hc)
      · intro f hf c m hc hcm c' hc'
        have hf' : ∃ g ∈ cfg.frames, g.mark = f.mark := by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
        obtain ⟨g, hg, hgm⟩ := hf'
        have hne : c ≠ cfg.top := by have := marks g hg; omega
        rw [Function.update_of_ne hne] at hc
        rw [← hgm]
        exact ok.layered g hg c m hc (by rw [hgm]; exact hcm) c' hc'
      · exact Nat.le_succ_of_le ok.mark_le
  | .compute s allocated => by
      refine ⟨ok.bounded, ok.closed, ?_, ?_, ok.mark_le, ok.stacked⟩ <;> dsimp only [Config.frames]
      · intro f hf c hc
        rcases List.mem_cons.1 hf with rfl | hf
        · exact allocated c hc
        · exact ok.held f (List.mem_cons_of_mem _ hf) c hc
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ok.layered cfg.current List.mem_cons_self
        · exact ok.layered f (List.mem_cons_of_mem _ hf)
  | .call args allocated => by
      refine ⟨ok.bounded, ok.closed, ?_, ?_, Nat.le_refl _, ?_⟩ <;> dsimp only [Config.frames]
      · intro f hf c hc
        rcases List.mem_cons.1 hf with rfl | hf
        · exact allocated c hc
        · exact ok.held f hf c hc
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ok.downward_top
        · exact ok.layered f hf
      · exact ⟨ok.mark_le, fun c hc => ok.bounded c (ok.held _ List.mem_cons_self c hc),
          ok.stacked⟩
  | .ret (caller := caller) (rest := rest) v popped allocated => by
      have stacked := ok.stacked
      rw [popped] at stacked
      obtain ⟨hm, -, hrest⟩ := stacked
      have inCallers : ∀ f ∈ caller :: rest, f ∈ cfg.frames := fun f hf =>
        List.mem_cons_of_mem _ (popped ▸ hf)
      refine ⟨ok.bounded, ok.closed, ?_, ?_, Nat.le_trans hm ok.mark_le, hrest⟩ <;>
        dsimp only [Config.frames]
      · intro f hf c hc
        rcases List.mem_cons.1 hf with rfl | hf
        · rcases LiveState.refers_cons.1 hc with hc | hc
          · exact allocated c hc
          · exact ok.held caller (inCallers _ List.mem_cons_self) c hc
        · exact ok.held f (inCallers _ (List.mem_cons_of_mem _ hf)) c hc
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ok.layered caller (inCallers _ List.mem_cons_self)
        · exact ok.layered f (inCallers _ (List.mem_cons_of_mem _ hf))

/-- **Every transition keeps the machine sound.** -/
theorem Step.sound {cfg' : Config Tag Imm} (ok : Sound cfg) : Step cfg cfg' → Sound cfg'
  | .plain p => p.sound ok
  | .tailCollect args φ h' top' allocated col => by
      have downB := ok.layered _ List.mem_cons_self
      refine ⟨col.bounded, col.copying.closed ok.closed, ?_, ?_, col.boundary_le, ok.stacked⟩ <;>
        dsimp only [Config.frames]
      · intro f hf d hd
        rcases List.mem_cons.1 hf with rfl | hf
        · obtain ⟨c, hc, rfl⟩ := LiveState.refers_rename.1 hd
          exact col.copying.forwards.allocated (.root (.inr hc)) (allocated c hc)
        · have hd' := (ok.callers_below f hf).2 d hd
          rw [col.old_kept downB hd']
          exact ok.held f (List.mem_cons_of_mem _ hf) d hd
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact col.downward downB (Nat.le_refl _) downB
        · exact col.downward downB (ok.callers_below f hf).1
            (ok.layered f (List.mem_cons_of_mem _ hf))
  | .regionEnd (caller := caller) (rest := rest) v φ h' top' popped allocated col => by
      have downB := ok.layered _ List.mem_cons_self
      have below := ok.callers_below
      rw [popped] at below
      have stacked := ok.stacked
      rw [popped] at stacked
      obtain ⟨hm, -, hrest⟩ := stacked
      have inFrames : ∀ f ∈ caller :: rest, f ∈ cfg.frames := fun f hf =>
        List.mem_cons_of_mem _ (popped ▸ hf)
      refine ⟨col.bounded, col.copying.closed ok.closed, ?_, ?_,
        Nat.le_trans hm col.boundary_le, hrest⟩ <;> dsimp only [Config.frames]
      · intro f hf d hd
        have old : ∀ g ∈ caller :: rest, LiveState.Refers g.live d → h' d ≠ none :=
          fun g hg hg' => by
            rw [col.old_kept downB ((below g hg).2 d hg')]
            exact ok.held g (inFrames g hg) d hg'
        rcases List.mem_cons.1 hf with rfl | hf
        · rcases LiveState.refers_cons.1 hd with hd | hd
          · obtain ⟨c, hc, rfl⟩ := Held.refers_rename.1 hd
            exact col.copying.forwards.allocated (.root (.inr hc)) (allocated c hc)
          · exact old caller List.mem_cons_self hd
        · exact old f (List.mem_cons_of_mem _ hf) hd
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact col.downward downB hm (ok.layered caller (inFrames _ List.mem_cons_self))
        · exact col.downward downB (below f (List.mem_cons_of_mem _ hf)).1
            (ok.layered f (inFrames _ (List.mem_cons_of_mem _ hf)))

private theorem forall₂_congr_mem {α β : Type*} {P Q : α → β → Prop} :
    ∀ {l : List α} {m : List β}, (∀ a ∈ l, ∀ b, P a b ↔ Q a b) →
      (List.Forall₂ P l m ↔ List.Forall₂ Q l m)
  | [], _, _ => by rw [List.forall₂_nil_left_iff, List.forall₂_nil_left_iff]
  | _ :: _, [], _ => ⟨nofun, nofun⟩
  | a :: l, b :: m, hPQ => by
      rw [List.forall₂_cons, List.forall₂_cons, hPQ a List.mem_cons_self b,
        forall₂_congr_mem fun a' ha' => hPQ a' (List.mem_cons_of_mem _ ha')]

/-- **Tail collection preserves meaning.**  After a tail collection the configuration
means, frame by frame, what it would mean after the same tail call without collecting. -/
theorem tailCollect_preserves_meaning (ok : Sound cfg) {args : LiveState Tag ℕ Imm}
    {φ : ℕ → ℕ} {h' : Heap Tag ℕ Imm} {top' : ℕ}
    (col : CollectsAt cfg.current.mark (LiveState.Refers args) cfg.heap φ h' top')
    (ms : List (List (Tree Tag Imm))) :
    Config.Denotes ⟨h', top', ⟨cfg.current.mark, LiveState.rename φ args⟩, cfg.callers⟩ ms ↔
      Config.Denotes ⟨cfg.heap, cfg.top, ⟨cfg.current.mark, args⟩, cfg.callers⟩ ms := by
  cases ms with
  | nil => exact ⟨nofun, nofun⟩
  | cons m ms =>
    simp only [Config.Denotes, Config.frames, List.forall₂_cons]
    exact and_congr (col.frame_meaning (fun c hc => .inr hc) m)
      (forall₂_congr_mem fun f hf ts => col.old_frame_meaning (ok.callers_below f hf).2 ts)

/-- **Region end preserves meaning.**  After a region end the configuration means, frame
by frame, what it would mean after the same return without collecting. -/
theorem regionEnd_preserves_meaning (ok : Sound cfg) {caller : Frame Tag Imm}
    {rest : List (Frame Tag Imm)} (popped : cfg.callers = caller :: rest) {v : Held Tag ℕ Imm}
    {φ : ℕ → ℕ} {h' : Heap Tag ℕ Imm} {top' : ℕ}
    (col : CollectsAt cfg.current.mark v.Refers cfg.heap φ h' top')
    (ms : List (List (Tree Tag Imm))) :
    Config.Denotes ⟨h', top', ⟨caller.mark, v.rename φ :: caller.live⟩, rest⟩ ms ↔
      Config.Denotes ⟨cfg.heap, cfg.top, ⟨caller.mark, v :: caller.live⟩, rest⟩ ms := by
  have cov := ok.regionEnd_covered popped v
  have below := ok.callers_below
  rw [popped] at below
  have callerOld : ∀ c, LiveState.Refers caller.live c → c < cfg.current.mark :=
    (below caller List.mem_cons_self).2
  have renamed : v.rename φ :: caller.live = LiveState.rename φ (v :: caller.live) := by
    simp only [LiveState.rename, List.map_cons]
    congr 1
    exact (LiveState.rename_eq_self fun c hc => col.old_fixed c (callerOld c hc)).symm
  cases ms with
  | nil => exact ⟨nofun, nofun⟩
  | cons m ms =>
    simp only [Config.Denotes, Config.frames, List.forall₂_cons]
    rw [renamed]
    exact and_congr (col.frame_meaning (cov _ List.mem_cons_self) m)
      (forall₂_congr_mem fun f hf ts =>
        col.old_frame_meaning (below f (List.mem_cons_of_mem _ hf)).2 ts)

/-- **The scheme simulates the plain machine.**  Every step from a sound configuration
reaches a sound configuration that means, frame by frame, what some plain step means. -/
theorem Step.simulates {cfg' : Config Tag Imm} (ok : Sound cfg) (step : Step cfg cfg') :
    Sound cfg' ∧ ∃ plain, Plain cfg plain ∧ ∀ ms, cfg'.Denotes ms ↔ plain.Denotes ms := by
  refine ⟨step.sound ok, ?_⟩
  cases step with
  | plain p => exact ⟨_, p, fun _ => Iff.rfl⟩
  | tailCollect args φ h' top' allocated col =>
    exact ⟨_, .compute args allocated, tailCollect_preserves_meaning ok col⟩
  | regionEnd v φ h' top' popped allocated col =>
    exact ⟨_, .ret v popped allocated, regionEnd_preserves_meaning ok popped col⟩

end Invariant

end Scheme

/-! ## The handoff example

The callee (mark 0) has allocated `left 1` at cell 0 and garbage at cell 1, and returns
`pair` unboxed with a field referring to cell 0.  The caller then allocates `right 2` at
cell 2 and tail-calls with what it holds. -/

/-- The heap before the caller's allocation. -/
def calleeHeap : Heap Shape ℕ ℕ
  | 0 => some ⟨.left, [.imm 1]⟩
  | 1 => some ⟨.dead, []⟩
  | _ => none

def beforeHandoff : Config Shape ℕ := ⟨calleeHeap, 2, ⟨0, []⟩, [⟨0, []⟩]⟩

def afterHandoff : Config Shape ℕ :=
  ⟨calleeHeap, 2, ⟨0, [.unboxed ⟨.pair, [.ref 0]⟩]⟩, []⟩

def beforeTailCall : Config Shape ℕ := ⟨exampleHeap, 3, ⟨0, exampleState⟩, []⟩

theorem beforeHandoff_sound : Sound beforeHandoff := by
  refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
  · intro c hc
    simp only [beforeHandoff, calleeHeap] at hc ⊢
    split at hc <;> simp_all
  · intro c n hc c' hc'
    simp only [beforeHandoff, calleeHeap] at hc
    split at hc <;> cases hc <;> simp [Node.Refers] at hc'
  · intro f hf c hc
    simp only [beforeHandoff, Config.frames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp [LiveState.Refers] at hc
  · intro f hf c n _ hcm
    simp only [beforeHandoff, Config.frames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp at hcm
  · exact ⟨Nat.le_refl _, fun c hc => by simp [LiveState.Refers] at hc, trivial⟩

theorem handoff_step : Step beforeHandoff afterHandoff :=
  .plain (.ret (cfg := beforeHandoff) (caller := ⟨0, []⟩) (rest := [])
    (.unboxed ⟨Shape.pair, [.ref 0]⟩) rfl
    fun c hc => by
      simp only [Held.Refers, Node.Refers, List.mem_singleton, Child.ref.injEq] at hc
      subst hc
      simp [beforeHandoff, calleeHeap])

theorem allocation_step : Step afterHandoff beforeTailCall := by
  have heap : Function.update calleeHeap 2 (some ⟨.right, [.imm 2]⟩) = exampleHeap := by
    funext c
    rcases c with _ | _ | _ | c <;> simp [calleeHeap, exampleHeap]
  have step := Plain.alloc (cfg := afterHandoff) ⟨.right, [.imm 2]⟩ fun c hc => by
    simp [Node.Refers] at hc
  simp only [afterHandoff, heap] at step
  exact .plain step

/-- Roots of a tail collection that keeps only the boxed arguments. -/
def boxedRoots (s : LiveState Shape ℕ ℕ) (c : ℕ) : Prop := Held.boxed (.ref c) ∈ s

/-- **The failure mode.**  Fed by the handoff, a tail collection rooted only at the boxed
arguments does not cover the handed-off field. -/
theorem handoff_boxed_roots_uncovered :
    ¬ Covered 0 (boxedRoots exampleState) [⟨0, exampleState⟩] := by
  intro cov
  rcases cov _ List.mem_cons_self 0 ((exampleState_refers 0).2 (.inr rfl)) with h | h
  · omega
  · simp [boxedRoots, exampleState] at h

/-- **The failure mode breaks the meaning.**  Whatever such a collection copies, the
arguments no longer mean what they meant. -/
theorem handoff_boxed_roots_changes_meaning {φ : ℕ → ℕ} {h' : Heap Shape ℕ ℕ} {top' : ℕ}
    (col : CollectsAt 0 (boxedRoots exampleState) exampleHeap φ h' top') :
    beforeTailCall.Denotes [exampleMeaning] ∧
      ¬ Config.Denotes ⟨h', top', ⟨0, LiveState.rename φ exampleState⟩, []⟩ [exampleMeaning] := by
  refine ⟨.cons exampleState_denotes .nil, fun hd => ?_⟩
  refine omitted_field_changes_meaning (R := fun c => c < 0 ∨ boxedRoots exampleState c)
    (fun c hc => ?_) col.copying (List.forall₂_cons.1 hd).1
  rcases hc with hc | hc
  · omega
  · simpa [boxedRoots, exampleState] using hc

/-- **The scheme's roots are sound on the same handoff**: rooting the arguments with their
fields, the tail collection slides cell 2 to 1, frees cell 1, and preserves the meaning. -/
theorem handoff_rooted_preserves :
    CollectsAt 0 (LiveState.Refers exampleState) exampleHeap slide
        (copy exampleHeap slide slideOrigin) 2 ∧
      Step beforeTailCall
        ⟨copy exampleHeap slide slideOrigin, 2, ⟨0, LiveState.rename slide exampleState⟩, []⟩ ∧
      Config.Denotes
        ⟨copy exampleHeap slide slideOrigin, 2, ⟨0, LiveState.rename slide exampleState⟩, []⟩
        [exampleMeaning] := by
  have ho : IsOrigin exampleHeap (fun c => c < 0 ∨ LiveState.Refers exampleState c) slide
      slideOrigin := by
    intro d c
    rw [exampleHeap_reach_iff, exampleState_refers]
    simp only [slideOrigin, slide]
    split_ifs <;> simp <;> omega
  have col : CollectsAt 0 (LiveState.Refers exampleState) exampleHeap slide
      (copy exampleHeap slide slideOrigin) 2 := by
    refine ⟨ho.copying, fun c hc => absurd hc (Nat.not_lt_zero c), fun d hd => ?_, Nat.zero_le _⟩
    by_contra hge
    simp only [copy, slideOrigin] at hd
    split_ifs at hd <;> first | omega | simp at hd
  have ok : Sound beforeTailCall :=
    allocation_step.sound (handoff_step.sound beforeHandoff_sound)
  have allocated : ∀ c, LiveState.Refers exampleState c → exampleHeap c ≠ none := by
    intro c hc
    rcases (exampleState_refers c).1 hc with rfl | rfl <;> simp [exampleHeap]
  refine ⟨col, .tailCollect exampleState slide _ 2 allocated col, ?_⟩
  exact (tailCollect_preserves_meaning (cfg := beforeTailCall) ok col _).2
    (.cons exampleState_denotes .nil)

end Mettapedia.GSLT.Dynamics.RootedCopyingCollection
