module

public import Mettapedia.Machines.BinderDemand
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.CTerm

/-!
# Reusing an image across distinct placements of open terms

The co-de-Bruijn code splits a term into a relevant body and a thinning
back into its original scope. Name the free slots of each body in increasing
order, and read the actual image of each slot. This is a complete key for
the syntactic result within one shape. In particular, argument arrays,
cutoffs, and even the kind of operation can differ across the two uses.

The head type retains all observable constructor information. A typed
judgment or an effectful computation has its own observations in addition
to the syntactic image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SupportShape

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thin

variable {H : Type}

mutual
  /-- The shared term plan and the thinning use the same positions, even
  when several fields introduce different numbers of binders. -/
  theorem plan_free : ∀ (t : Term H) (i : Nat), SharedTerms.freeAt t i = freeAt t i
    | .idx _, _ => by simp
    | .node _ fs, i => by simp only [SharedTerms.freeAt_node,freeAt_node,plan_fields fs i]
  theorem plan_fields : ∀ (fs : Fields H) (i : Nat),
      SharedTerms.fieldsFreeAt fs i = fieldsFreeAt fs i
    | .nil, _ => by simp
    | .cons n body rest, i => by
      simp only [SharedTerms.fieldsFreeAt_cons,fieldsFreeAt_cons,plan_free body (i+n),plan_fields rest i]
end

def scope (t : Term H) : Thin := (encode t).1

def shape (t : Term H) : CTerm H := (encode t).2

def width (t : Term H) : Nat := ones (scope t)

def support (t : Term H) : List Nat := (List.range (width t)).map (sel (scope t))

def images (t : Term H) (σ : Nat → Term H) := (support t).map σ

theorem mem_support (t : Term H) (i : Nat) :
    i ∈ support t ↔ freeAt t i = true := by
  simp only [support,List.mem_map,List.mem_range,freeAt_iff_bit_encode,bit_iff_exists_sel]
  rfl

theorem increasing (t : Term H) : (support t).Pairwise (· < ·) := by
  rw [support,List.pairwise_map]
  exact List.pairwise_lt_range.imp (sel_lt_sel _)

theorem one_copy (t : Term H) : (support t).Nodup :=
  (increasing t).imp (fun h => ne_of_lt h)

/-- The set charged by the binding plan, without repetitions. -/
theorem requested (t : Term H) (i : Nat) :
    i ∈ support t ↔ i ∈ Plans.requests (Plans.prepare 0 t) := by
  rw [mem_support,Plans.support,Nat.add_zero,plan_free]

theorem relevant (t : Term H) : Relevant (width t) (shape t).toTree :=
  CTerm.relevant_toTree _ _ (encode_spec t).1.2

theorem recover (t : Term H) :
    Term.renameMany (sel (scope t)) (shape t).toTree = t := by
  rw [ScopedApplication.renameMany_selection]
  exact (encode_spec t).2

theorem read (t : Term H) (σ : Nat → Term H) :
    Term.substituteMany σ t =
    Term.substituteMany (fun j => σ (sel (scope t) j)) (shape t).toTree := by
  rw [← Term.substituteMany_rename σ (sel (scope t)) (shape t).toTree, recover]

theorem same_width {s t : Term H} (same : shape s = shape t) : width s = width t := by
  have a := relevant s
  rw [same] at a
  exact a.unique (relevant t)

theorem values_iff {s t : Term H} (same : shape s = shape t)
    (σ τ : Nat → Term H) :
    images s σ = images t τ ↔ ∀ i < width t, σ (sel (scope s) i) = τ (sel (scope t) i) := by
  simp only [images,support,List.map_map,Function.comp_def,same_width same,List.map_inj_left,
    List.mem_range]

theorem relevant_iff {m : Nat} {body : Term H} (rel : Relevant m body)
    (σ τ : Nat → Term H) :
    Term.substituteMany σ body = Term.substituteMany τ body ↔ ∀ i < m, σ i = τ i := by
  unfold Relevant at rel
  have eq := Plans.equal σ τ (Plans.prepare 0 body)
  simpa only [Plans.correct, underBinders_zero, Plans.support, Nat.add_zero, plan_free, rel] using eq

/-- Within one shape the key preserves and reflects equality. The
substitutions need not agree away from the support, or look up a
variable at the same numerical address. -/
theorem image_iff {s t : Term H} (same : shape s = shape t)
    (σ τ : Nat → Term H) :
    Term.substituteMany σ s = Term.substituteMany τ t ↔ images s σ = images t τ := by
  rw [read s,read t,same,relevant_iff (relevant t),values_iff same]

/-- Supply the recorded images to a relevant body in the order in
which the body requests its slots. No irrelevant filler is read. -/
theorem compact_read (t : Term H) (σ : Nat → Term H) :
    Term.substituteMany (slots (images t σ)) (shape t).toTree = Term.substituteMany σ t := by
  rw [read t,relevant_iff (relevant t)]
  intro j hj
  simp [slots,images,support,hj]

/-- A later simultaneous opening operates on the recorded images.
This also covers lifting, because a lifting is a substitution of indices. -/
theorem compose (t : Term H) (σ τ : Nat → Term H) :
    Term.substituteMany τ (Term.substituteMany σ t) =
      Term.substituteMany (slots ((images t σ).map (Term.substituteMany τ))) (shape t).toTree := by
  rw [Term.substituteMany_comp, ← compact_read t]
  simp only [images,List.map_map,Function.comp_def]

/-- Pulling a child through a stored edge agrees with evaluating that
child in its original scope. The first `depth` slots remain literal. -/
theorem child_key {depth : Nat} {parent child : Thin}
    (inside : Sub (back depth child) parent) (σ : Nat → Term H)
    {i : Nat} (live : i < ones child) :
    underBinders depth (fun j => σ (sel parent j)) (sel (edge depth parent child) i) =
      underBinders depth σ (sel child i) := by
  rw [← sel_edge inside live,sel_keepN,underBinders_eq,underBinders_eq]
  split
  · rfl
  · next outer =>
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

open Mettapedia.Machines.ImageAgreement
open Binders (start)

/-- Only indices crossing the cut are affected. The existing `View`
stores opening arguments innermost first, as arranged by `start`. -/
def assignment (v : Binders.View (Term H)) : Nat → Term H :=
  match v.action with
  | .lift n => fun i => .idx (if i < v.cut then i else i + n)
  | .apply values => underBinders v.cut (slots values)

theorem read_view (v : Binders.View (Term H)) :
    Images.read v = Term.substituteMany (assignment v) v.term := by
  obtain ⟨step,d,t⟩ := v
  cases step with
  | apply => rfl
  | lift n =>
    change Term.lift d n t =
      Term.substituteMany (fun i => .idx (if i < d then i else i+n)) t
    rw [lift_eq_rename,← ScopedApplication.renameMany_selection,Term.substituteMany_renaming]
    congr 1
    funext i
    rw [sel_keepN,sel_dropN,sel_nil]
    split <;> omega

/-- Translate an external argument row once. The spelling of the
constructor and the value installed in its annotated field are separate
entries in the underlying signature. -/
def openAt (t : Term H) (cut : Nat) (args : Array (Term H)) : Binders.View (Term H) :=
  { start t args with cut := cut }

theorem before_cut (t : Term H) (cut : Nat) (args : Array (Term H)) {i : Nat} (h : i < cut) :
    assignment (openAt t cut args) i = .idx i := by
  simp [openAt,start,assignment,underBinders_eq,h]

theorem within_cut (t : Term H) (cut : Nat) (args : Array (Term H)) {i : Nat}
    (inside : cut ≤ i) (live : i - cut < args.size) :
    assignment (openAt t cut args) i =
      Term.lift 0 cut args[args.size - 1 - (i-cut)] := by
  simp only [openAt,start,assignment,underBinders_eq,ite_eq_right (Nat.not_lt.mpr inside),slots]
  rw [List.getElem?_eq_getElem (by simpa using live),List.getElem_reverse]
  simp

theorem beyond_cut (t : Term H) (cut : Nat) (args : Array (Term H)) {i : Nat}
    (past : cut + args.size ≤ i) :
    assignment (openAt t cut args) i = .idx (i - args.size) := by
  have far : args.toList.reverse.length ≤ i-cut := by simp; omega
  simp only [openAt,start,assignment,underBinders_eq,ite_eq_right (show ¬i < cut by omega),
    slots,List.getElem?_eq_none far,Option.getD_none,List.length_reverse,Array.length_toList]
  simp [Term.lift]
  omega

/-- Two edits may use different local depths and different operations.
Agreement on corresponding slots is both necessary and sufficient when
the unplaced binding structures coincide. -/
theorem reuse_iff (a b : Binders.View (Term H)) (same : shape a.term = shape b.term) :
    Images.read a = Images.read b ↔
      images a.term (assignment a) = images b.term (assignment b) := by
  rw [read_view, read_view, image_iff same]

theorem closed (t : Term H) (empty : support t = []) (σ : Nat → Term H) :
    Term.substituteMany σ t = t := by
  have h := (image_iff (s := t) (t := t) rfl σ Term.idx).mpr (by simp [images,empty])
  simpa only [Term.substituteMany_ids] using h

/-- Every sufficient set of source positions contains the true support.
The claim concerns arbitrary opening maps, before evaluation of the result. -/
theorem minimal (t : Term H) (positions : Set Nat)
    (enough : ∀ σ τ : Nat → Term H, (∀ i ∈ positions, σ i = τ i) →
      Term.substituteMany σ t = Term.substituteMany τ t) :
    ∀ i ∈ support t, i ∈ positions := by
  intro i hi
  by_contra absent
  let σ : Nat → Term H := fun _ => .idx 0
  let τ : Nat → Term H := fun j => .idx (if j = i then 1 else 0)
  have eq := enough σ τ (by
    intro j hj
    have ne : j ≠ i := fun same => absent (same ▸ hj)
    simp [σ, τ, ne])
  have values := (image_iff (s := t) (t := t) rfl σ τ).mp eq
  have wrong := List.map_inj_left.mp values i hi
  simp [σ,τ] at wrong

/-- Only use a mask as the source of the support if every position is
representable. In particular a bit shared by two indices does not give
the rank of either one. -/
def residues (n : Nat) (t : Term H) : List Nat :=
  (support t).map fun i => i % n

theorem residues_exact {n : Nat} {t : Term H}
    (fits : ∀ i, freeAt t i = true → i < n) :
    residues n t = support t := by
  unfold residues
  calc
    _ = (support t).map id := List.map_congr_left
      (fun i hi => Nat.mod_eq_of_lt (fits i ((mem_support t i).mp hi)))
    _ = _ := List.map_id _

namespace Controls

/-- The same free variable at two depths. A third field is bound. -/
def twice (i : Nat) : Term Nat :=
  .node 7 (.cons 1 (.idx (i+1)) (.cons 3 (.idx (i+3)) (.cons 1 (.idx 0) .nil)))

theorem placed :
    shape (twice 2) = shape (twice 5) ∧ support (twice 2) = [2] ∧ support (twice 5) = [5] := by
  decide +kernel

/-- Lifting the first placement by two and eliminating an unused
argument from the second both put the variable at position four. -/
theorem cross_operation :
    Images.read ⟨.lift 2,1,twice 2⟩ =
      Images.read (openAt (twice 5) 1 #[.idx 16]) := by
  apply (reuse_iff _ _ placed.1).mpr
  change images (twice 2) _ = images (twice 5) _
  rw [images,images,placed.2.1,placed.2.2,List.map_singleton,List.map_singleton,
    beyond_cut _ _ _ (by decide)]
  rfl

theorem changed_depth :
    Images.read (openAt (twice 2) 2 #[.idx 0]) ≠
      Images.read (openAt (twice 2) 1 #[.idx 0]) := by
  intro eq
  have wrong := (reuse_iff (openAt (twice 2) 2 #[.idx 0]) (openAt (twice 2) 1 #[.idx 0]) rfl).mp eq
  change images (twice 2) _ = images (twice 2) _ at wrong
  rw [images,images,placed.2.1,List.map_singleton,List.map_singleton,
    within_cut _ _ _ (by decide) (by decide),beyond_cut _ _ _ (by decide)] at wrong
  simp [Term.lift] at wrong

theorem alias_not_identity :
    residues 32 (twice 0) = residues 32 (twice 32) ∧
    support (twice 0) ≠ support (twice 32) := by
  decide +kernel

end Controls

end Mettapedia.Machines.Places.SupportShape
